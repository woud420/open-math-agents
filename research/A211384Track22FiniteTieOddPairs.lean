import A211384Track22FiniteTieOddFour

/-!
# Pairing the four odd deletions of an even modulus up to 42x
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_five_left (h : Prior n) (hr : 5≤r) (ht : 13≤t) (hu : 2*r≤t ∨ 9≤r) (hi : r<t)
    (hx : 6≤x) (hd : 2*(r*(t*x))≤42*y) (hn : 42*y<n) :
    Q 2 (t*x)*Q 2 (r*x)*a (r*x)≤a (10*y) := by
  have hh := Nat.mul_le_mul_right (t*x) hr
  by_cases he : 2*r≤t
  · exact even_pair_separate he (by omega)
  have h₁ := Nat.mul_le_mul_right (t*x) (by omega : 9≤r)
  have h₂ := Nat.mul_le_mul_right (r*x) (by omega : 13≤t)
  rw [Nat.mul_left_comm t r] at h₂
  have h₃ := Nat.mul_le_mul ht hx
  by_cases hh : 2*t≤3*r
  · exact h.even_pair_middle (by omega) hi (by omega) (by omega) hh (by omega)
  exact h.five_pair (by omega) hi (by omega) (by omega) (by omega) (by omega)

theorem Prior.tie_five_right (h : Prior n) (hu : 11≤u)
    (hs : IsPrime s) (hl : 3≤s) (hi : s<u) (hx : 6≤x) (hd : 2*(s*(u*x))≤42*y) (hn : 42*y<n) :
    Q 2 (u*x)*Q 2 (s*x)*a (s*x)≤a (14*y) := by
  have hh := Nat.mul_le_mul_right (u*x) hl
  by_cases he : 2*s≤u
  · exact even_pair_separate he (by omega)
  have h₀ := lane_small_prime hs (by omega : 3<s)
  have h₁ := Nat.mul_le_mul_right (u*x) (by omega : 7≤s)
  have h₂ := Nat.mul_le_mul_right (s*x) hu
  rw [Nat.mul_left_comm u s] at h₂
  have h₃ := Nat.mul_le_mul hu hx
  exact h.five_pair (by omega) hi (by omega) (by omega) (by omega) (by omega)

theorem Prior.tie_five_main (h : Prior n)
    (hr' : IsPrime r) (hr : 3≤r) (hs : 5≤s) (ht : 11≤t) (hu : 13≤u)
    (h₁ : r<t) (h₂ : s<u) (h₃ : 2*s≤u ∨ 9≤s) (hx : 0<x)
    (hd : 2*(r*(s*(t*(u*x))))≤42*y) (hn : 42*y<n) :
    8*(2*(r*(s*(t*(u*x)))))* (spanFee 2 r s t (u*x)*Q 2 (r*(s*(t*x))))≤
      a (21*y)*a (14*y)*a (10*y) := by
  have h₄ := h.tie_five_right ht hr' hr h₁
    (Nat.le_trans (by decide) (Nat.mul_le_mul hs (Nat.mul_le_mul hu hx)) : 6≤s*(u*x))
    (by rw [Nat.mul_left_comm t s];exact hd) hn
  have h₅ := h.tie_five_left hs hu h₃ h₂
    (Nat.le_trans (by decide) (Nat.mul_le_mul hr (Nat.mul_le_mul ht hx)) : 6≤r*(t*x))
    (by exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hd) hn
  have h₆ := five_even_pay hr hs (by omega : 7≤t) (by omega : 7≤u) hx
  have h₇ := term_mono (by omega : r*(s*(t*(u*x)))≤21*y)
  unfold spanFee
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₆)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul (Nat.mul_le_mul h₇ h₄) h₅)

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_five_left
#print axioms A211384Rounding.Prior.tie_five_right
#print axioms A211384Rounding.Prior.tie_five_main
