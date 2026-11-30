; COMMAND-LINE: --check-proofs
; EXPECT: unsat
; The rewriter turns the read into 1: it skips the store at false and reads
; the store at true. The proof of MACRO_ARRAYS_NORMALIZE_OP replays that as
; rewrite steps of a term conversion, one per store, and the element stored
; at false is the read the first step leaves, (select (store a true 1) true).
; As post-rewrites, the second step applied to that element first, after
; which the first step no longer matched the term, and the expansion failed.
(set-logic QF_ALIA)
(declare-const a (Array Bool Int))
(assert (= 0 (select (store (store a true 1) false (select (store a true 1) true)) true)))
(check-sat)
