import A211384Track21Range2
import A211384Track21Range3
import A211384Track21Range5
import A211384Track21Range7

/-!
# No quotient decrease with both prime deletions at most five million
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

theorem far_base : a 1165709^2 < a 5000000 :=
  joint_square (xs:=[5000000]) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem far_monotone (hh : y≤u) (hl : m<t) (ha : a u^2<a m) :
    a y^2<a t :=
  (Nat.pow_le_pow_left (increasing.monotone hh) 2).trans_lt (ha.trans (increasing hl))

theorem far_large (hz : 1<z) (hh : p≤q) (hd : mult p (q*z)< mult p z)
    (hp₇ : 7≤p) (hl : 5000000<p*(q*z)) (hu : q*z≤5000000) : False := by
  have h₀ : a (q*z)^2 < a (p*(q*z)) := by
    by_cases h₁ : 5000000≤7*(q*z)
    · exact (range_7 h₁ hu).trans_le (increasing.monotone (Nat.mul_le_mul_right _ hp₇))
    exact far_monotone (by omega : q*z≤1165709) hl far_base
  have h₁ := Nat.le_mul_of_pos_right (mult p z) (pos _ (by omega : 0<z))
  have h₂ := increasing.monotone (Nat.mul_le_mul_right z hh)
  rw [mult_eq p z] at h₂
  have h₃ := hd.trans_le (h₁.trans h₂)
  have h₄ := Nat.mul_le_mul_right (a (q*z)) h₃.le
  rw [←mult_eq,←sq] at h₄
  exact h₀.not_ge h₄

theorem far_side (hp : p.Prime) (ho : p≠2 ∨ q≠2) (hq : q.Prime)
    (hz : 1<z) (hh : p≤q) (hd : mult p (q*z)< mult p z) :
    5000000<q*z := by
  by_contra! hu
  have hl : 5000000<p*q*z := by
    by_contra! ht
    exact no_decrease ⟨p,q,z,hp,hq,ho,hz,by omega,hd⟩
  rw [mul_assoc] at hl
  have hp₂ := hp.two_le
  by_cases h : p=2
  · subst p
    exact hd.not_ge (range_2 hz (Nat.mul_le_mul_right _ (by omega)) hl.le hu).le
  by_cases h' : p=3
  · subst p
    exact hd.not_ge (range_3 hz (Nat.mul_le_mul_right _ hh) hl.le hu).le
  by_cases h'' : p=5
  · subst p
    exact hd.not_ge (range_5 hz (Nat.mul_le_mul_right _ hh) hl.le hu).le
  have hp₇ : 7≤p := by have := hp.eq_two_or_odd; omega
  exact far_large hz hh hd hp₇ hl hu

theorem First.far (h : First p q z) (ho : p≤q) : 5000000<q*z :=
  far_side h.hp h.ho h.hq h.hz ho h.hd

theorem First.double_product (h : First p q z) : 10000000<p*q*z := by
  rcases le_total p q with ho|ho
  · have := Nat.mul_le_mul_right (q*z) h.hp.two_le
    rw [mul_assoc]
    have := h.far ho
    omega
  have := Nat.mul_le_mul_right (p*z) h.hq.two_le
  rw [mul_comm p q,mul_assoc]
  have := h.swap.far ho
  omega

theorem no_decrease_ten : ¬Decrease 10000001 := by
  intro he
  obtain ⟨p,q,z,h,hl⟩ := first_iff.mp he
  exact h.double_product.not_ge (by omega)

theorem finite_product_ten (hx : 0<x) (hy : 0<y) (hz : 1<z) (ho : ¬2∣x ∨ ¬2∣y)
    (hl : x*y*z≤10000000) : a (x*z)*a (y*z)≤a (x*y*z)*a z :=
  super no_decrease_ten hx hy hz ho (by omega)

end A211384Track20
#print axioms A211384Track20.far_side
#print axioms A211384Track20.First.far
#print axioms A211384Track20.First.double_product
#print axioms A211384Track20.no_decrease_ten
#print axioms A211384Track20.finite_product_ten
