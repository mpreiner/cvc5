; COMMAND-LINE: --arrays-exp --incremental --check-proofs --check-proofs-complete
; EXPECT: unsat
; EXPECT: unsat
; EXPECT: unsat
; EXPECT: unsat
; EXPECT: unsat
; EXPECT: unsat
; Two different array values are disequal. The rewriter decides it, and the
; proof reads both at an index where their elements differ: a store index
; (the second and fourth), or one neither stores at when only the defaults
; differ (the third). Two constant arrays (the first) differ at every index
; and are read at their extensionality skolem, which needs no value of the
; index sort, of which an uninterpreted sort (the sixth) has none to print.
; For arrays of arrays (the fifth), the elements are array values themselves,
; and their disequality is proved the same way.
(set-logic ALL)
(declare-sort U 0)
(declare-datatypes ((E 0)) (((A) (B) (C))))
(push 1)
(assert (= ((as const (Array Int Int)) 0) ((as const (Array Int Int)) 1)))
(check-sat)
(pop 1)
(push 1)
(assert (= (store ((as const (Array Int Int)) 0) 1 2) (store ((as const (Array Int Int)) 0) 1 3)))
(check-sat)
(pop 1)
(push 1)
(assert (= (store ((as const (Array Int Int)) 0) 1 2) (store ((as const (Array Int Int)) 1) 1 2)))
(check-sat)
(pop 1)
(push 1)
(assert (= (store ((as const (Array E Bool)) false) B true) ((as const (Array E Bool)) false)))
(check-sat)
(pop 1)
(push 1)
(assert (= ((as const (Array Int (Array Int Int))) ((as const (Array Int Int)) 0)) ((as const (Array Int (Array Int Int))) (store ((as const (Array Int Int)) 0) 5 1))))
(check-sat)
(pop 1)
(push 1)
(assert (= ((as const (Array U Int)) 0) ((as const (Array U Int)) 1)))
(check-sat)
(pop 1)
