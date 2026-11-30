; COMMAND-LINE: --incremental --check-proofs
; EXPECT: unsat
; EXPECT: unsat
; EXPECT: unsat
; The input is unsat at the base user level, so all three queries get the
; prop engine's proof of the first one, which it caches. The second query's
; assumption (= i e) is preprocessed to (= e i), a literal that a theory lemma
; of that proof assumes in its scope. Connecting the proof to the second
; query's assertions replaced that leaf in place by its preprocessing proof
; from (= i e), so the last query, which no longer has the assumption, got a
; proof with the free assumption (= i e).
(set-logic QF_UFDT)
(declare-datatype E ((e) (f)))
(declare-const i E)
(declare-fun p (E) Bool)
(assert (p i))
(assert (not (p e)))
(assert (not (p f)))
(check-sat)
(check-sat-assuming ((= i e)))
(check-sat)
