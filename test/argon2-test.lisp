;;;; test/argon2-test.lisp -- BLAKE2b (RFC 7693) and Argon2 (RFC 9106).  BLAKE2b:
;;;; RFC 7693 Appendix A ("abc"), then unkeyed and keyed digests of 1, 32 and 64 bytes
;;;; over input[i] = i mod 251, from the blake2 crate 0.10.6 (keyed with key[i] = i).
;;;; Argon2: the RFC 9106 section 5 vectors (d / i / id, version 0x13, secret and
;;;; associated data, 4 lanes), plus outputs of the argon2 crate 0.5.3 for other
;;;; shapes: OWASP parameters (19456 KiB, t=2, p=1: what Scruple wallets use), an
;;;; empty password, a 100-byte tag over 2 lanes, odd memory sizes.  Streaming
;;;; BLAKE2b in uneven pieces and a copied state.  RUN signals an error on any failure.

(defpackage #:natrium.argon2-test (:use #:cl) (:export #:run))
(in-package #:natrium.argon2-test)

(defvar *fail* 0) (defvar *pass* 0)
(defun hex (v) (format nil "~(~{~2,'0x~}~)" (coerce v 'list)))
(defun check (name got want)
  (if (string= got want) (incf *pass*)
      (progn (incf *fail*) (format t "~&FAIL ~a~%  got  ~a~%  want ~a~%" name got want))))
(defun input (n)
  (let ((v (natrium:make-u8v n))) (dotimes (i n v) (setf (aref v i) (mod i 251)))))
(defun bytes-of (n byte) (natrium:make-u8v n byte))

;;; (length size digest)
(defparameter *blake2b* '(
(0 1 "2e")
(0 32 "0e5751c026e543b2e8ab2eb06099daa1d1e5df47778f7787faab45cdf12fe3a8")
(0 64 "786a02f742015903c6c6fd852552d272912f4740e15847618a86e217f71f5419d25e1031afee585313896444934eb04b903a685b1448b755d56f701afe9be2ce")
(1 1 "a1")
(1 32 "03170a2e7597b7b7e3d84c05391d139a62b157e78786d8c082f29dcf4c111314")
(1 64 "2fa3f686df876995167e7c2e5d74c4c7b6e48f8068fe0e44208344d480f7904c36963e44115fe3eb2a3ac8694c28bcb4f5a0f3276f2e79487d8219057a506e4b")
(127 1 "86")
(127 32 "f2fe67ff342e21b8f45e8f2e0bcd1d9243245d50ee6c78042e9c491388791c72")
(127 64 "b6292669ccd38d5f01caae96ba272c76a879a45743afa0725d83b9ebb26665b731f1848c52f11972b6644f554c064fa90780dbbbf3a89d4fc31f67df3e5857ef")
(128 1 "f4")
(128 32 "c3582f71ebb2be66fa5dd750f80baae97554f3b015663c8be377cfcb2488c1d1")
(128 64 "2319e3789c47e2daa5fe807f61bec2a1a6537fa03f19ff32e87eecbfd64b7e0e8ccff439ac333b040f19b0c4ddd11a61e24ac1fe0f10a039806c5dcc0da3d115")
(129 1 "c7")
(129 32 "f7f3c46ba2564ff4c4c162da1f5b605f9f1c4aa6a20652a9f9a337c1a2f5b9c9")
(129 64 "f59711d44a031d5f97a9413c065d1e614c417ede998590325f49bad2fd444d3e4418be19aec4e11449ac1a57207898bc57d76a1bcf3566292c20c683a5c4648f")
(255 1 "77")
(255 32 "d9ef0fc521b4266d16df662bec231bc2ec3989e7adeaf63169c295dc239dbbea")
(255 64 "fe2c02da499516b0e9fb2dd70c49eb3629039f632e20a880946fb7bc97a7ab09deb7d48774d7f0648141c9d9ede19ae6e0dbf07863a128cf4b00195f0f179f74")
(256 1 "59")
(256 32 "582f782226018ec33076bd8d1c42413530ac7e1126260ffc0f306ba3befc3f24")
(256 64 "93463ac058b6163eb43be3f5bb32b28541498f4e3366f1effe253ad44e1e076e41c3616046027c82a7124f8f4746668ad10b12e8e25a95ac8f3151df01cd5a93")
(300 1 "56")
(300 32 "940563f11807c8ba3192299e05cf544b82463742c8a5e80c2a5d81751cd8b0ca")
(300 64 "3a482b7748b0bdc43c3d00c080890c10e57a9aa5618f78b86067eb7eaae4942acd96d827accbc16958364ae5b0df6105bbd3b15445092eba1137b5f69c1070f1")
))

;;; (length key-length size digest), key[i] = i
(defparameter *blake2b-keyed* '(
(0 64 64 "10ebb67700b1868efb4417987acf4690ae9d972fb7a590c2f02871799aaa4786b5e996e8f0f4eb981fc214b005f42d2ff4233499391653df7aefcbc13fc51568")
(0 16 32 "037c7d740ea795902b5aebe210fafffff1f627f74010f8dc79c0d5b8a9fb5847")
(1 64 64 "961f6dd1e4dd30f63901690c512e78e4b45e4742ed197c3c5e45c549fd25f2e4187b0bc9fe30492b16b0d0bc4ef9b0f34c7003fac09a5ef1532e69430234cebd")
(1 16 32 "20afe9eeba554c48bb19ecd1ab00b74983ce31a4aaa638ca0f60a6aa895794ee")
(128 64 64 "72065ee4dd91c2d8509fa1fc28a37c7fc9fa7d5b3f8ad3d0d7a25626b57b1b44788d4caf806290425f9890a3a2a35a905ab4b37acfd0da6e4517b2525c9651e4")
(128 16 32 "dd8916a99bcfb015fa42b63b831a8f8e9d1875e6c595704e9c2e5fefb2df2c6c")
(129 64 64 "64475dfe7600d7171bea0b394e27c9b00d8e74dd1e416a79473682ad3dfdbb706631558055cfc8a40e07bd015a4540dcdea15883cbbf31412df1de1cd4152b91")
(129 16 32 "20344d7bd83502a3472abfd36026b9b186e063f51d9b702f8b07350d1c2aa818")
(300 64 64 "4ccfba7aad3d1ca30697e34fb32bbfaece64b6136d94a98c3e5f2225c0a46cc96c793b1ba922fa6c4c3a30561f7aab2381217d9fd1268bcd34381d32e2b698e5")
(300 16 32 "8fd2f4e043185bc1f8004c357904c61e5ee2d6a5fa59b42817946815e8f7ed95")
))

;;; (name type password salt memory iterations parallelism tag-length secret ad tag)
(defparameter *argon2* (list
  (list "RFC 9106 5.1 Argon2d" :argon2d (bytes-of 32 1) (bytes-of 16 2) 32 3 4 32 (bytes-of 8 3) (bytes-of 12 4) "512b391b6f1162975371d30919734294f868e3be3984f3c1a13a4db9fabe4acb")
  (list "RFC 9106 5.2 Argon2i" :argon2i (bytes-of 32 1) (bytes-of 16 2) 32 3 4 32 (bytes-of 8 3) (bytes-of 12 4) "c814d9d1dc7f37aa13f0d77f2494bda1c8de6b016dd388d29952a4c4672b6ce8")
  (list "RFC 9106 5.3 Argon2id" :argon2id (bytes-of 32 1) (bytes-of 16 2) 32 3 4 32 (bytes-of 8 3) (bytes-of 12 4) "0d640df58d78766c08c037a34a8b53c9d01ef0452d75b65eb52520e96b01e659")
  (list "argon2id OWASP (Scruple wallet)" :argon2id (natrium:ascii->bytes "correct horse battery staple") (bytes-of 16 #x5a) 19456 2 1 32 nil nil "27e243dea797c62dfcb35d571c67988e6567ded1f467720dc9255193d984b018")
  (list "argon2id empty password" :argon2id (natrium:make-u8v 0) (bytes-of 8 0) 8 1 1 32 nil nil "9f147c5923c505e876f831c165fbd5a261670c60f85bea5d8fed76941c60a24e")
  (list "argon2id 100-byte tag, 2 lanes" :argon2id (natrium:ascii->bytes "password") (natrium:ascii->bytes "somesaltsomesalt") 64 2 2 100 nil nil "17d6064f157ec27e7d69775b0dd7b2d23902315bafe5124386e6a68b4e5c76378f5650bec4dec4da26d7bb60102608fa69afd97e4e6bb33cc4a468553beebff427571a56764148be41d3f8e9e287f9fdb40719bd05264a167e0ec8baa0fa8208712676c9")
  (list "argon2i 3 lanes, 1000 KiB" :argon2i (natrium:ascii->bytes "pw") (bytes-of 16 1) 1000 3 3 64 nil nil "9b4b8bc9226a754a29bf996664178766580f44a62071b0c2df87a17930b71273d39df24c1dc2b36b4ba5bcac4971102dfa7ba5cd883429d62dc6455ffc63adfa")
  (list "argon2d 37 KiB, 16-byte tag" :argon2d (natrium:ascii->bytes "pw") (bytes-of 12 2) 37 1 1 16 nil nil "e2ec40d0f3bacd376526001d0875e9f4")))

(defun run ()
  (setf *fail* 0 *pass* 0)
  (check "BLAKE2b-512 abc (RFC 7693 A)" (hex (natrium:blake2b (natrium:ascii->bytes "abc")))
         "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d17d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923")
  (loop for (n size want) in *blake2b*
        do (check (format nil "BLAKE2b-~d len ~d" size n) (hex (natrium:blake2b (input n) :size size)) want))
  (loop for (n klen size want) in *blake2b-keyed*
        do (let ((key (natrium:make-u8v klen)))
             (dotimes (i klen) (setf (aref key i) i))
             (check (format nil "keyed BLAKE2b-~d key ~d len ~d" size klen n)
                    (hex (natrium:blake2b (input n) :size size :key key)) want)))
  ;; streaming in uneven pieces, and a copied state finishing independently
  (let* ((data (input 300)) (st (natrium:make-blake2b-state :size 32)))
    (loop for (a b) on '(0 1 2 127 128 129 255 256 300) while b
          do (natrium:blake2b-update st data :start a :end b))
    (let ((copy (natrium:blake2b-copy-state st)))
      (check "BLAKE2b streaming" (hex (natrium:blake2b-final st)) (hex (natrium:blake2b data :size 32)))
      (natrium:blake2b-update copy (natrium:ascii->bytes "x"))
      (check "BLAKE2b copied state"  (hex (natrium:blake2b-final copy))
             (hex (natrium:blake2b (concatenate 'natrium:u8v data (natrium:ascii->bytes "x")) :size 32)))))
  (loop for (name type pw salt m tc p len secret ad want) in *argon2*
        do (check name (hex (natrium:argon2 type pw salt :memory m :iterations tc :parallelism p
                                                         :tag-length len :secret secret :ad ad))
                  want))
  (check "argon2id wrapper" (hex (natrium:argon2id (natrium:ascii->bytes "correct horse battery staple")
                                                   (bytes-of 16 #x5a)))
         (car (last (fourth *argon2*))))
  (format t "~&argon2: ~d passed, ~d failed~%" *pass* *fail*)
  (unless (zerop *fail*) (error "argon2: ~d failures" *fail*)))
