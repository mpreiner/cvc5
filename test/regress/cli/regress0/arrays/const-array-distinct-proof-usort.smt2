; COMMAND-LINE: --arrays-exp --check-proofs
; EXPECT: unsat
; Two pairs of different array values that differ only at indices neither
; stores at, over an index sort whose values can contain a value of the
; uninterpreted sort U, which a proof cannot mention: the first value of the
; index sort that neither stores at is (some @U_0) of (Option U) for the first
; pair, and a store at a value of U of (Array U Int) for the second. The first
; pair's disequality is then proved by the rewriter's DISTINCT_VALUES step,
; which the CPC signature does not cover for arrays (a trust step there); the
; second pair is read at another constant array, (const -1).
(set-logic ALL)
(declare-sort U 0)
(declare-datatype OU ((none) (some (val U))))
(assert (or
  (= (store ((as const (Array OU Int)) 0) none 1) ((as const (Array OU Int)) 1))
  (= (store (store ((as const (Array (Array U Int) Int)) 0) ((as const (Array U Int)) 0) 1) ((as const (Array U Int)) 1) 1) ((as const (Array (Array U Int) Int)) 1))))
(check-sat)
