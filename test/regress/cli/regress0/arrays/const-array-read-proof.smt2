; COMMAND-LINE: --arrays-exp --incremental --check-proofs --check-proofs-complete
; EXPECT: unsat
; EXPECT: unsat
; The rewriter turns a read over a store into a read of a constant array when
; the indices are distinct values, Int or datatype constructors, and the read
; into the constant array's element. The proof of each rewrite chains
; array-read-over-write2, whose condition needs the indices distinct (by
; evaluation, or DT_CONS_EQ_CLASH), and ARRAYS_SELECT_CONST; both of those
; must be available in the subgoals of rewrite reconstruction.
(set-logic ALL)
(declare-datatypes ((E 0)) (((A) (B) (C))))
(declare-const i Int)
(declare-const x Int)
(push 1)
(assert (not (= (select (store ((as const (Array Int Int)) 1) 0 (select ((as const (Array Int Int)) 1) i)) 2) 1)))
(check-sat)
(pop 1)
(assert (not (= (select (store ((as const (Array E Int)) 2) B x) A) 2)))
(check-sat)
