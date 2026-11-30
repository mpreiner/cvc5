; COMMAND-LINE: --arrays-exp --check-proofs --check-proofs-complete
; EXPECT: unsat
; Different array values that differ only at indices neither stores at, over
; an index sort of arrays over the uninterpreted sort U. Its values after the
; first constant array, from the enumerator, are stores at a value of U, which
; a proof cannot mention; the proof reads both at another constant array
; instead: (const -1) for the first pair, (const true) for the second, a
; constant array of constant arrays for the third.
(set-logic ALL)
(declare-sort U 0)
(assert (or
  (= (store (store ((as const (Array (Array U Int) Int)) 0) ((as const (Array U Int)) 0) 1) ((as const (Array U Int)) 1) 1) ((as const (Array (Array U Int) Int)) 1))
  (= (store ((as const (Array (Array U Bool) Int)) 0) ((as const (Array U Bool)) false) 1) ((as const (Array (Array U Bool) Int)) 1))
  (= (store ((as const (Array (Array U (Array U Int)) Int)) 0) ((as const (Array U (Array U Int))) ((as const (Array U Int)) 0)) 1) ((as const (Array (Array U (Array U Int)) Int)) 1))))
(check-sat)
