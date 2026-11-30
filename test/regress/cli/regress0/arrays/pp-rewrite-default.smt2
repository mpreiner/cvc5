; COMMAND-LINE: --check-proofs --check-proofs-complete
; EXPECT: unsat
(set-logic QF_ABV)
(declare-sort U 0)
(declare-const i U)
(declare-const j U)
(declare-const a (Array U (_ BitVec 1)))
(declare-const b (Array U (_ BitVec 1)))
(assert (not (= i j)))
(assert (or (= i j) (= (select (store a i #b0) j) (bvadd #b1 (select b j)))))
(assert (= a b))
(check-sat)
