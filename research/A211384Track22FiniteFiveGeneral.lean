import A211384Track22FiniteFivePair
import A211384Track22FiniteSpanSupportFive

/-!
# Pairing the four odd deletions of an even modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem five_even_pay (hr : 3≤r) (hs : 5≤s) (ht : 7≤t) (hu : 7≤u)
    (hx : 0<x) : 8*(2*(r*(s*(t*(u*x)))))≤a (r*(s*(u*x)))*a (r*(s*(t*x))) := by
  have ha := Nat.mul_le_mul hr (Nat.mul_le_mul hs (Nat.mul_le_mul hu hx))
  have hb := Nat.mul_le_mul hr (Nat.mul_le_mul hs (Nat.mul_le_mul ht hx))
  have hw := Nat.mul_le_mul (corner_linear (by omega : 15≤r*(s*(u*x))))
    (corner_linear (by omega : 15≤r*(s*(t*x))))
  have h₁ := Nat.mul_le_mul (Nat.le_refl (3*3)) (Nat.mul_le_mul hr (Nat.mul_le_mul hs hx))
  have h₂ := Nat.mul_le_mul_right (r*(s*(t*(u*x)))) (by omega : 8*2≤3*3*(r*(s*x)))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₂
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hw))

theorem Prior.five_even_main (h : Prior n)
    (hr : 3≤r) (hs : 5≤s) (ht : 11≤t) (hu : 13≤u)
    (h₁ : r<t) (h₂ : s<u) (h₃ : 2*s≤u ∨ 9≤s) (hx : 0<x)
    (hd : 2*(r*(s*(t*(u*x))))≤420*y) (hn : 420*y<n) :
    8*(2*(r*(s*(t*(u*x)))))* (spanFee 2 r s t (u*x)*Q 2 (r*(s*(t*x))))≤
      a (231*y)*a (165*y)*a (105*y) := by
  have h₄ := h.five_pair_right ht hr h₁
    (Nat.le_trans (by decide) (Nat.mul_le_mul hs (Nat.mul_le_mul hu hx)) : 6≤s*(u*x))
    (by rw [Nat.mul_left_comm t s];exact hd) hn
  have h₅ := h.five_pair_left hs hu h₃ h₂
    (Nat.le_trans (by decide) (Nat.mul_le_mul hr (Nat.mul_le_mul ht hx)) : 6≤r*(t*x))
    (by exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hd) hn
  have h₆ := five_even_pay hr hs (by omega : 7≤t) (by omega : 7≤u) hx
  have h₇ := term_mono (by omega : r*(s*(t*(u*x)))≤231*y)
  unfold spanFee
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₆)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul (Nat.mul_le_mul h₇ h₄) h₅)

end A211384Rounding
#print axioms A211384Rounding.five_even_pay
#print axioms A211384Rounding.Prior.five_even_main
