; COMMAND-LINE: --check-proofs-complete
; EXPECT: unsat
; The rewriter proves the equality false by DISTINCT_VALUES between the empty
; sequence and the value of the reversed sequence, a constant sequence whose
; concatenation of units is not a term of the input. The CPC printer's test
; whether it handles the step traversed that concatenation after the last
; reference to it was gone.
(set-logic ALL)
(assert (= (seq.rev (seq.++ (seq.unit 0) (seq.unit 1))) (as seq.empty (Seq Int))))
(check-sat)
