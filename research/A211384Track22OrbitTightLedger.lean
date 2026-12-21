import A211384Track22OrbitTightArbitrary

/-!
# A joint bound for disjoint reversed intervals with arbitrary increments
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

inductive OrbitReverseSum (p : Nat) : Nat → Nat → Nat → Nat → Prop
| empty {i j : Nat} (h : i ≤ j) : OrbitReverseSum p i j 0 0
| next {i j x y t u b c : Nat} (hx : x ≤ y)
    (hl : i ≤ t*y) (hm : t*y < u*x)
    (rest : OrbitReverseSum p (u*x) j b c) :
    OrbitReverseSum p i j (a x + b) (Q t y*(a y - a x) + c)

theorem OrbitReverseSum.total (hs : OrbitReverseSum p i j b c) :
    a i + b ≤ a j + c := by
  induction hs with
  | empty h => exact term_mono h
  | @next i j x y t u b c hx hl hm _ ih =>
    have hd : Q t y < Q u x := by
      apply Nat.lt_of_not_ge
      intro hu
      have := Nat.mul_le_mul hu (term_mono hx)
      rw [quot, quot] at this
      have := gap (Nat.le_of_lt hm)
      omega
    have hv := Nat.mul_le_mul_right (a x) (show Q t y+1 ≤ Q u x from hd)
    rw [Nat.add_mul, Nat.one_mul, quot] at hv
    have hh := Nat.mul_le_mul_left (Q t y) (term_mono hx)
    rw [quot] at hh
    rw [Nat.mul_sub, quot]
    have := term_mono hl
    omega

theorem OrbitTight.ledger (h : OrbitTight p) (hs : OrbitReverseSum p i j b c)
    (hl : (p-1)*p ≤ i) (hr : j < p*p) : b < a p + c := by
  have := hs.total
  have := h.narrow hl hr
  omega

end A211384Rounding
#print axioms A211384Rounding.OrbitReverseSum.total
#print axioms A211384Rounding.OrbitTight.ledger
