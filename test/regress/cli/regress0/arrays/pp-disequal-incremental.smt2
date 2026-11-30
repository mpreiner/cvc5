; COMMAND-LINE: -i
; EXPECT: sat
; EXPECT: unsat
; The assertions are preprocessed at the first check, before the arrays
; theory's preprocessing equality engine knows i = k. Asserting it makes
; j != i follow there, and the default solver's read-over-write lemma for
; (select (store (store b i v) j (select c j)) i) was then preprocessed to
; true, as ppRewrite reduced that read to (select (store b i v) i): the second
; answer was sat.
(set-logic QF_AUFBV)
(declare-sort U 0)
(declare-sort E 0)
(declare-const a (Array U E))
(declare-const b (Array U E))
(declare-const c (Array U E))
(declare-const j U)
(declare-const i U)
(declare-const k U)
(declare-const m U)
(declare-const v E)
(declare-const w E)
(declare-const n E)
(assert (not (= j k)))
(assert (= (store a m n) (store (store b i v) j (select (store c k w) j))))
(assert (not (= (select (store a m n) i) v)))
(assert (not (= m i)))
(check-sat)
(assert (= i k))
(check-sat)
