#lang racket

(require rackunit)

(define (apply-env env y k^)
  (match env
    [`(empty-env) (error 'value-of "unbound identifier")]
    [`(extend-env ,a^ ,env^)
     (if (zero? y)
         (apply-k k^ a^)
         (apply-env env^ (sub1 y) k^))]))

(define (apply-closure c a k^)
  (match c
    [`(closure ,body^ ,env^)
     (value-of-cps body^ (extend-env a env^) k^)]))

(define (apply-k k v)
  (match k
    [`(empty-k) v]
    [`(mult-outer-k ,nexp2^ ,env^ ,k^)
     (value-of-cps nexp2^ env^ (make-mult-inner-k v k^))]
    [`(mult-inner-k ,v1^ ,k^)
     (apply-k k^ (* v1^ v))]
    [`(sub1-k ,k^) (apply-k k^ (sub1 v))]
    [`(zero-k ,k^) (apply-k k^ (zero? v))]
    [`(if-k ,conseq^ ,alt^ ,env^ ,k^)
     (if v
         (value-of-cps conseq^ env^ k^)
         (value-of-cps alt^ env^ k^))]
    [`(throw-k ,v-exp^ ,env^)
     (value-of-cps v-exp^ env^ v)]
    [`(let-k ,body^ ,env^ ,k^)
     (value-of-cps body^ (extend-env v env^) k^)]
    [`(app-outer-k ,rand^ ,env^ ,k^)
     (value-of-cps rand^ env^ (make-app-inner-k v k^))]
    [`(app-inner-k ,f^ ,k^)
     (apply-closure f^ v k^)]
    [else (k v)]))

(define (extend-env a^ env^)
  `(extend-env ,a^ ,env^))

(define (make-closure body^ env^)
  `(closure ,body^ ,env^))

(define (make-mult-outer-k nexp2^ env^ k^)
  `(mult-outer-k ,nexp2^ ,env^ ,k^))

(define (make-mult-inner-k v1^ k^)
  `(mult-inner-k ,v1^ ,k^))

(define (make-sub1-k k^)
  `(sub1-k ,k^))

(define (make-zero-k k^)
  `(zero-k ,k^))

(define (make-if-k conseq^ alt^ env^ k^)
  `(if-k ,conseq^ ,alt^ ,env^ ,k^))

(define (make-throw-k v-exp^ env^)
  `(throw-k ,v-exp^ ,env^))

(define (make-let-k body^ env^ k^)
  `(let-k ,body^ ,env^ ,k^))

(define (make-app-inner-k f^ k^)
  `(app-inner-k ,f^ ,k^))

(define (make-app-outer-k rand^ env^ k^)
  `(app-outer-k ,rand^ ,env^ ,k^))

;; value-of-cps: lex-expr env k -> val
;; Purpose: Delivers the value of expr in the env to the continuation k.
(define (value-of-cps expr env k)
  (match expr
    [`(const ,cexpr) (apply-k k cexpr)]
    [`(mult ,nexp1 ,nexp2)
     (value-of-cps nexp1 env (make-mult-outer-k nexp2 env k))]     
    [`(sub1 ,nexp) (value-of-cps nexp env (make-sub1-k k))]
    [`(zero ,nexp) (value-of-cps nexp env (make-zero-k k))]
    [`(if ,test ,conseq ,alt)
     (value-of-cps test env (make-if-k conseq alt env k))]
    [`(letcc ,body)
     (value-of-cps body (extend-env k env) k)]
    [`(throw ,k-exp ,v-exp)
     (value-of-cps k-exp env (make-throw-k v-exp env))]               
    [`(let ,e ,body)
     (value-of-cps e env (make-let-k body env k))]               
    [`(var ,y) (apply-env env y k)]
    [`(lambda ,body)
     (apply-k k (make-closure body env))]              
    [`(app ,rator ,rand)
     (value-of-cps rator env (make-app-outer-k rand env k))]))
                              
(define (empty-env)
  `(empty-env))

(define (empty-k)
  `(empty-k))