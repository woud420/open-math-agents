import A211384Track22FiniteSlotEither

/-!
# Keeping two earlier terms for the polynomial estimate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.slot_pair (h : Prior n) (hr : 3≤r) (hs : 7≤s) (hl : r<s) (hx : 0<x)
    (he : d=2*(r*(s*x))) (hn : d≤n) :
    Q 2 (s*x)*Q 2 (r*x)*a (r*x)≤a (d-1) := by
  have h₁ := Nat.mul_le_mul_right (s*x) hr
  have h₂ := Nat.mul_pos (by omega : 0<s) hx
  by_cases ht : 2*r≤s
  · exact even_pair_separate ht (by omega)
  have h₃ := Nat.mul_le_mul_right (s*x) (by omega : 4≤r)
  exact h.even_pair_near (by omega) hl hx (by omega) (by omega)

theorem Prior.slot_pair_four (h : Prior n) (hr : 3≤r) (hs : r<s) (ht : s<t)
    (hl : 7≤t) (hx : 0<x) (hc : OddSupport r s t x)
    (he : d=2*(r*(s*(t*x)))) (hn : d≤n) :
    a (r*(s*x))*a (r*(t*x))*modulus d≤a (d-1)^3 := by
  have h₁ := h.slot_pair hr hl (by omega)
    (Nat.mul_pos (by omega : 0<s) hx) (by rw [Nat.mul_left_comm t s];exact he) hn
  rw [Nat.mul_left_comm t s] at h₁
  have h₂ := Nat.mul_le_mul_right (r*(t*x)) (by omega : 2≤s)
  rw [Nat.mul_left_comm s r] at h₂
  have hu := Nat.mul_pos (by omega : 0<t) hx
  have hv := Nat.mul_pos (by omega : 0<r) hu
  have hw := Nat.mul_pos (by omega : 0<s) hu
  have hz := Nat.mul_pos (by omega : 0<r) hw
  have h₃ := span_delete twoPrime (by omega) (by omega) (by omega) hx hc
  have h₄ := Nat.mul_le_mul_right (a (r*(s*(t*x)))) h₃
  rw [pitch (by decide : 1<2) hz,←he] at h₄
  have h₅ : Q 2 (r*(t*x))*a (r*(t*x))≤a (d-1) := by
    rw [quot];exact term_mono (by omega)
  rw [Nat.pow_succ,Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h₄) (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₅) (term_mono (by omega : r*(s*(t*x))≤d-1))))

end A211384Rounding
#print axioms A211384Rounding.Prior.slot_pair
#print axioms A211384Rounding.Prior.slot_pair_four
