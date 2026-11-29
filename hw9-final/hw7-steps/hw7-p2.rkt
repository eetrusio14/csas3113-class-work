#lang racket

(require rackunit)

(define (apply-env env y k^)
  (env y k^))

(define (apply-closure c a k^) (c a k^))

(define (apply-k k v) (k v))

(define (extend-env a env)
  (lambda (y k^)
    (if (zero? y)
        (apply-k k^ a)
        (apply-env env (sub1 y) k^))))

;; value-of-cps: lex-expr env k -> val
;; Purpose: Delivers the value of expr in the env to the continuation k.
(define (value-of-cps expr env k)
  (match expr
    [`(const ,cexpr) (apply-k k cexpr)]
    [`(mult ,nexp1 ,nexp2)
     (value-of-cps nexp1 env
                   (lambda (v1)
                     (value-of-cps nexp2 env
                                   (lambda (v2)
                                     (apply-k k (* v1 v2))))))]
    [`(sub1 ,nexp) (value-of-cps nexp env (lambda (v) (apply-k k (sub1 v))))]
    [`(zero ,nexp) (value-of-cps nexp env (lambda (v) (apply-k k (zero? v))))]
    [`(if ,test ,conseq ,alt)
     (value-of-cps test env
                   (lambda (t)
                     (if t
                         (value-of-cps conseq env k)
                         (value-of-cps alt env k))))]
    [`(letcc ,body)
     (value-of-cps body (extend-env k env) k)]
    [`(throw ,k-exp ,v-exp)
     (value-of-cps k-exp env
                   (lambda (k^) (value-of-cps v-exp env k^)))]
    [`(let ,e ,body)
     (value-of-cps e env 
                   (lambda (a)
                     (value-of-cps body
                                   (lambda (y k^)
                                     (if (zero? y)
                                         (apply-k k^ a )
                                         (apply-env env (sub1 y) k^)))
                                   k)))]
    [`(var ,y) (apply-env env y k)]
    [`(lambda ,body)
     (apply-k k (lambda (a k^)
          (value-of-cps body
                        (lambda (y k^)
                                     (if (zero? y)
                                         (apply-k k^ a)
                                         (apply-env env (sub1 y) k^)))
                        k)))]
    [`(app ,rator ,rand)
     (value-of-cps rator env
                   (lambda (c)
                     (value-of-cps rand env
                                   (lambda (a) (apply-closure c a k)))))]))
                 
(define empty-env
  (lambda ()
    (lambda (y k^)
      (error 'value-of "unbound identifier"))))

(define empty-k
  (lambda ()
    (lambda (v)
      v)))
     