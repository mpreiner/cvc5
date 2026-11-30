; COMMAND-LINE: --arrays-exp --check-proofs --check-proofs-complete
; EXPECT: unsat
; A read at i + 1 over stores at i, i + 2, i + 3 and i + 5 into a constant
; array. The indices are distinct by rewriting, so the rewriter skips the
; stores and reads the constant array's element. Proving that in one rewrite
; chains array-read-over-write2 with an arithmetic condition per store and
; ARRAYS_SELECT_CONST in the innermost subgoal, deeper than rewrite
; reconstruction searches, so the rewrite was trusted. The read of the
; constant array is now a rewrite of its own.
(set-logic QF_ABVLIA)
(declare-const i Int)
(declare-const x (_ BitVec 2))
(assert (not (= (select (store (store (store (store ((as const (Array Int (_ BitVec 2))) #b10) i x) (+ 2 i) #b01) (+ 3 i) #b00) (+ 5 i) #b00) (+ 1 i)) #b10)))
(check-sat)
