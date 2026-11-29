#lang racket

(require rackunit)

;; value-of-cps: lex-expr env k -> val
;; Purpose: Delivers the value of expr in the env to the continuation k.
(define (value-of-cps expr env k)
  (match expr
    [`(const ,cexpr) (k cexpr)]
    [`(mult ,nexp1 ,nexp2)
     (value-of-cps nexp1 env
                   (lambda (v1)
                     (value-of-cps nexp2 env
                                   (lambda (v2)
                                     (k (* v1 v2))))))]
    [`(sub1 ,nexp) (value-of-cps nexp env (lambda (v) (k (sub1 v))))]
    [`(zero ,nexp) (value-of-cps nexp env (lambda (v) (k (zero? v))))]
    [`(if ,test ,conseq ,alt)
     (value-of-cps test env
                   (lambda (t)
                     (if t
                         (value-of-cps conseq env k)
                         (value-of-cps alt env k))))]
    [`(letcc ,body)
     (value-of-cps body (lambda (y k^)
                          (if (zero? y)
                              (k^ k)
                              (env (sub1 y) k^)))
                   k)]
    [`(throw ,k-exp ,v-exp)
     (value-of-cps k-exp env
                   (lambda (k^) (value-of-cps v-exp env k^)))]
    [`(let ,e ,body)
     (value-of-cps e env
                   (lambda (a)
                     (value-of-cps body
                                   (lambda (y k^)
                                     (if (zero? y)
                                         (k^ a )
                                         (env (sub1 y) k^)))
                                   k)))]
    [`(var ,y) (env y k)]
    [`(lambda ,body)
     (k (lambda (a ^k)
          (value-of-cps body
                                   (lambda (y k^)
                                     (if (zero? y)
                                         (k^ a )
                                         (env (sub1 y) k^)))
                                   k)))]
    [`(app ,rator ,rand)
     (value-of-cps rator env
                   (lambda (c)
                     (value-of-cps rand env
                                   (lambda (a) (c a k)))))]))
                 
(define empty-env
  (lambda ()
    (lambda (y k^)
      (error 'value-of "unbound indentifier"))))

(define empty-k
  (lambda ()
    (lambda (v)
      v)))

(define (apply-env env y k^)
  (env y k^))
     