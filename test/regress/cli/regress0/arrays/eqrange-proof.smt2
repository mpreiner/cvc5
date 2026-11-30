; REQUIRES: unrestricted-mode
; COMMAND-LINE: --arrays-exp --check-proofs --check-proofs-complete
; EXPECT: unsat
; eqrange is expanded into its definition, a quantified formula, by
; ARRAYS_EQ_RANGE_EXPAND, which the CPC signature has as arrays-eq-range-expand
; (expert).
(set-logic ALL)
(declare-sort Element 0)
(declare-const a (Array (_ BitVec 3) Element))
(declare-const b (Array (_ BitVec 3) Element))
(declare-const j (_ BitVec 3))
(assert (eqrange a b (_ bv0 3) j))
(assert (eqrange a b (bvadd j (_ bv1 3)) (_ bv7 3)))
(assert (exists ((i (_ BitVec 3))) (not (= (select a i) (select b i)))))
(check-sat)
