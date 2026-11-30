; COMMAND-LINE: --arrays-exp
; EXPECT: unsat
; The element of a constant array, an array value here, is also a subterm of
; the assertion elsewhere, so a printer with let binding names it. That name
; must be bound before the term that holds the constant array, which the dump
; tester checks by solving the printed benchmark.
(set-logic ALL)
(declare-const y (Array Int (Array Int Int)))
(declare-const z (Array Int Int))
(declare-const b Bool)
(assert (and (= z (store ((as const (Array Int Int)) 0) 5 1)) (distinct z (store ((as const (Array Int Int)) 0) 5 1)) (or b (= y ((as const (Array Int (Array Int Int))) (store ((as const (Array Int Int)) 0) 5 1)))) (= y ((as const (Array Int (Array Int Int))) (store ((as const (Array Int Int)) 0) 5 1)))))
(check-sat)
