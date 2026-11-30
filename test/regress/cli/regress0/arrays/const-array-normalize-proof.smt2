; COMMAND-LINE: --arrays-exp --incremental --check-proofs --check-proofs-complete
; EXPECT: unsat
; EXPECT: unsat
; EXPECT: unsat
; EXPECT: unsat
; EXPECT: unsat
; EXPECT: unsat
; The rewriter normalizes a store over an array value into an array value,
; and proves it by MACRO_ARRAYS_NORMALIZE_CONSTANT, which is elaborated by
; extensionality: at the index where the two would differ, both read the same
; element of each store index, and their defaults elsewhere. The stores are
; reordered (the first), overwritten (the second), or store the default (the
; third). Over a finite index sort the normal form may have another default,
; when the stores cover the sort (the last three, over 1-bit indices, a
; datatype and Bool); then the index is one of the store indices by
; QUANT_COVER_CARD.
(set-logic ALL)
(declare-datatypes ((E 0)) (((A) (B) (C))))
(push 1)
(assert (not (= (store (store ((as const (Array Int Int)) 0) 1 4) 2 5) (store (store ((as const (Array Int Int)) 0) 2 5) 1 4))))
(check-sat)
(pop 1)
(push 1)
(assert (not (= (store (store ((as const (Array Int Int)) 0) 1 4) 1 5) (store ((as const (Array Int Int)) 0) 1 5))))
(check-sat)
(pop 1)
(push 1)
(assert (not (= (store (store ((as const (Array Int Int)) 0) 1 4) 1 0) ((as const (Array Int Int)) 0))))
(check-sat)
(pop 1)
(push 1)
(assert (not (= (store (store ((as const (Array (_ BitVec 1) Int)) 0) #b0 1) #b1 1) ((as const (Array (_ BitVec 1) Int)) 1))))
(check-sat)
(pop 1)
(push 1)
(assert (not (= (store (store (store ((as const (Array E Int)) 0) A 1) B 1) C 1) ((as const (Array E Int)) 1))))
(check-sat)
(pop 1)
(push 1)
(assert (not (= (store (store ((as const (Array Bool Int)) 0) true 1) false 1) ((as const (Array Bool Int)) 1))))
(check-sat)
(pop 1)
