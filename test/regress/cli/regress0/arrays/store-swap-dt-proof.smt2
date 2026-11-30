; COMMAND-LINE: --check-proofs --check-proofs-complete
; EXPECT: unsat
; The rewriter orders stores at distinct value indices (MACRO_ARRAYS_
; NORMALIZE_OP), which is reconstructed from array-store-swap. Its condition,
; that the two indices differ, is here between datatype constructors, which
; evaluation does not decide; DISTINCT_VALUES does.
(set-logic ALL)
(declare-datatypes ((E 0)) (((A) (B))))
(declare-const a (Array E Int))
(declare-const x Int)
(assert (not (= (store (store a B x) A 2) (store (store a A 2) B x))))
(check-sat)
