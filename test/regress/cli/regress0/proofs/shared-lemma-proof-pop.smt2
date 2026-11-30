; COMMAND-LINE: --incremental --check-proofs-complete
; EXPECT: unsat
; EXPECT: unsat
; EXPECT: unsat
; Each query's proof includes the proof of the datatype split lemma, which
; outlives the queries. Processing the final proofs of the first two queries
; merged subproofs inside it in place, which removed its proof of true. The
; SAT proof of the last query has the leaf true, which merging closes by that
; proof of true, as it does when there is a single query; left free, the
; final scope justified it by an unexpanded MACRO_SR_PRED_INTRO.
(set-logic QF_DT)
(declare-datatype E ((e)))
(declare-const i E)
(assert (distinct e i))
(check-sat-assuming (true))
(check-sat-assuming (true))
(check-sat)
