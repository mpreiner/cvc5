; COMMAND-LINE: --incremental --check-proofs
; EXPECT: sat
; EXPECT: sat
; EXPECT: unsat
; EXPECT: unsat
; A read over a store at another datatype constructor is rewritten to a read
; of the array. Reconstructing that rewrite needs the two constructors
; disequal, which evaluation does not prove; the proof was cyclic before
; DISTINCT_VALUES was tried for it (found by fuzzing, with both array
; solvers).
(set-logic ALL)
(declare-const e (_ BitVec 1))
(declare-datatype E ((e2) (e2_)))
(declare-fun f ((_ BitVec 2)) (Array E (_ BitVec 2)))
(check-sat)
(check-sat)
(assert (not (= (select (f ((_ zero_extend 1) e)) e2) (select (store (f ((_ zero_extend 1) e)) e2_ (_ bv0 2)) e2))))
(check-sat)
(check-sat)
