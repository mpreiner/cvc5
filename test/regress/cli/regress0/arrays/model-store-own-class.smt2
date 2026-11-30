; COMMAND-LINE: --arrays-exp --check-models
; EXPECT: sat
; The value collectModelValues builds for the class of a starts with
; (store c0 1 (select a 1)), which is the term a is equal to. Model
; normalization kept that term until its class had a value, which it never
; got: a's value waited on itself, and get-model printed a in terms of a.
(set-logic QF_ALIA)
(declare-const a (Array Int Int))
(declare-const i Int)
(assert (= (select (store ((as const (Array Int Int)) 1) 0 0) 0) (select (store ((as const (Array Int Int)) 0) 0 (select ((as const (Array Int Int)) 1) 0)) i)))
(assert (= a (store ((as const (Array Int Int)) 0) (select ((as const (Array Int Int)) 1) 0) (select a 1))))
(check-sat)
