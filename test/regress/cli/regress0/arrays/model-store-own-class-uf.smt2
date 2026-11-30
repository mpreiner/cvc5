; COMMAND-LINE: --arrays-exp --check-models
; EXPECT: sat
; Index i is of an uninterpreted sort, so it gets its value from the model
; builder after the arrays' values are first normalized. That normalization
; rewrites the value of the class of (store c1 i #b000) to a store chain over
; that very term, which then could not be replaced until its class had a
; value.
(set-logic QF_AUFBV)
(declare-sort U 0)
(declare-const x Bool)
(declare-const a (Array U (_ BitVec 3)))
(declare-const i U)
(assert (not (= ((as const (Array U (_ BitVec 3))) (_ bv0 3)) (ite x (store ((as const (Array U (_ BitVec 3))) (_ bv1 3)) i (_ bv0 3)) a))))
(check-sat)
