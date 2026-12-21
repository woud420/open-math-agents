import A211384Track22OrbitTightLedger

/-!
# Transport through a short block with no restriction on the value at its top
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

structure OrbitBand (k n b : Nat) : Prop where
  pos : 0 < b
  small : a n ≤ a k + b

theorem OrbitBand.budget (h : OrbitBand k n b) (hi : k ≤ i) (hj : j < n) :
    a j < a i + b := by
  have := h.small
  have := term_mono hi
  have := gap (Nat.le_of_lt hj)
  omega

theorem OrbitBand.control (h : OrbitBand k n b) (hi : k ≤ i) (hj : j < n)
    (hs : OrbitReverseSum p i j x y) : x < b + y := by
  have := h.budget hi hj
  have := hs.total
  omega

theorem OrbitBand.transfer (h : OrbitBand k n b) (hx : x ≤ y)
    (hl : k ≤ s*x) (hr : t*y < n) (hb : b ≤ a x) :
    Q t y ≤ Q s x := by
  have := h.budget hl hr
  apply Nat.le_of_not_lt
  intro hu
  have hh := Nat.mul_le_mul (show Q s x + 1 ≤ Q t y from hu) (term_mono hx)
  rw [Nat.add_mul, Nat.one_mul, quot, quot] at hh
  omega

theorem OrbitBand.step (h : OrbitBand k n b)
    (hl : k ≤ t*(q-1)) (hr : t*q < n) (hb : b ≤ a (q-1))
    (hq : a q = a (q-1) + 1) (hp : 1 < q) :
    Q t (q-1) = Q t q ∨ a q + t ≤ Q t (q-1) := by
  have ho := h.transfer (by omega) hl hr hb
  by_cases he : Q t (q-1) = Q t q
  · exact Or.inl he
  right
  have hh := Nat.mul_le_mul_right (a q) (show Q t q+1 ≤ Q t (q-1) by omega)
  rw [Nat.add_mul, Nat.one_mul, quot, hq, Nat.mul_add, Nat.mul_one, quot] at hh
  have hg := gap (Nat.mul_le_mul_left t (show q-1 ≤ q by omega))
  have hv : t*q = t*(q-1)+t := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  omega

end A211384Rounding
#print axioms A211384Rounding.OrbitBand.control
#print axioms A211384Rounding.OrbitBand.transfer
#print axioms A211384Rounding.OrbitBand.step
