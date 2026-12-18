import A211384Track21QuadShift

/-!
# A quotient decrease for every aligned step of width at most 1250000
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


open A211384Direct20

theorem odd_width_far (h : Aligned n p q l V) (he : ¬Decrease n) :
    1250000<q-p := by
  by_contra! ht
  have hl := odd_shift_small h he ht
  subst l
  have hx := (long_gap h he).1
  have ho : 2∣q-p := by
    have := h.odd
    have := h.order
    have := h.left.eq_two_or_odd
    have := h.right.eq_two_or_odd
    omega
  obtain ⟨d,hd⟩ := ho
  have hh : 5000000<5*(q-p) := by
    by_contra! hh
    have hm := strict_two_large (by omega : 8645≤q-p)
      (Nat.mul_le_mul_right _ (by decide : 3≤5)) hh
    rw [←h.cofactor.1,(h.doubling he).2.2 (by decide)] at hm
    omega
  have h₀ := h.rectangle (mt h.cross_decrease he) (dvd_refl _) (by decide : 3∣5+1)
  have h₁ := factor_identity 5 3 (Nat.sub_pos_of_lt h.order)
  rw [h₀,mul_comm (mult 3 (q-p))] at h₁
  have h₂ := Nat.eq_of_mul_eq_mul_left
    (h.size.trans (mult_lower (Nat.sub_pos_of_lt h.order) 5)) h₁
  have hu := h.grid_gap.2
  have h₃ := mono_product he (by decide : 0<3) (by omega : 1<5*d)
    (by decide : 0<2) (.inl (by decide)) (by omega)
  rw [show 2*(5*d)=5*(q-p) by omega,h₂] at h₃
  exact (mid_q3 (by omega : 2470000≤5*d) (by omega)).not_ge
    (h₃.trans (early_q3 hx ht))

theorem width_decrease (h : Aligned n p q l V)
    (ht : q-p≤1250000 ∨ (2∣l ∧ q-p≤2500000)) : Decrease n := by
  by_contra he
  rcases ht with ht|⟨hl,ht⟩
  · exact ht.not_gt (odd_width_far h he)
  exact ht.not_gt (even_far h he hl)

end A211384Track20
#print axioms A211384Track20.odd_width_far
#print axioms A211384Track20.width_decrease
