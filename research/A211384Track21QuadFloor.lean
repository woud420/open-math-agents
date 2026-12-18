import A211384Track21QuadSeed
import A211384Aligned20Residue

/-!
# A uniform quadrupling floor and the odd composite case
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


set_option exponentiation.threshold 5000
private theorem cover_q4 (hx : 1<x) (hu : 2^1100< mult 3 x)
    (hj : 0<k) (ha : n≤k*x) (hb : 3*(k*x)≤4*n)
    (he : ¬Decrease N) (hn : 4*n<N) :
    2^1100< mult 4 n := by
  have h₀ := mono_product he (by decide : 0<3) hx hj (.inl (by decide))
    (by rw [mul_assoc];exact hb.trans_lt hn)
  have h₁ := Nat.mul_lt_mul_of_pos_right (hu.trans_le h₀)
    (pos _ (by have := Nat.le_mul_of_pos_left x hj;omega : 0<k*x))
  rw [←mult_eq] at h₁
  apply Nat.lt_of_mul_lt_mul_right (a:=a n)
  rw [←mult_eq]
  exact (Nat.mul_le_mul_left _ (increasing.monotone ha)).trans_lt
    (h₁.trans_le (increasing.monotone hb))

theorem far_q4 (he : ¬Decrease N) (hn : 4*n<N) (hl : 2500000≤n) :
    2^1100< mult 4 n := by
  obtain ⟨a,b,c⟩ := anchors_q3
  by_cases h : n≤3000000
  · exact cover_q4 (by decide) a (by decide : 0<1) h (by omega) he hn
  by_cases h : n≤4000000
  · exact cover_q4 (by decide) b (by decide : 0<1) h (by omega) he hn
  by_cases h : n≤4620000
  · exact cover_q4 (by decide) c (by decide : 0<1) h (by omega) he hn
  by_cases h : n≤6000000
  · exact cover_q4 (by decide) a (by decide : 0<2) h (by omega) he hn
  by_cases h : n≤8000000
  · exact cover_q4 (by decide) b (by decide : 0<2) h (by omega) he hn
  by_cases h : n≤9000000
  · exact cover_q4 (by decide) a (by decide : 0<3) h (by omega) he hn
  exact cover_q4 (by decide) a (Nat.succ_pos (n/3000000)) (by omega) (by omega) he hn

theorem odd_factor_four (h : Aligned n p q l V) (he : ¬Decrease n)
    (ho : ¬2∣l) (hl : r*s=l) (hr : 1<r) (hs : 4≤ s) :
    1250000<q-p := by
  by_contra! ht
  have hx := (odd_factor_reach h he ho hl hr (by omega) (by omega)).1
  have hu : 4*(r*(q-p))<n := by
    have h₀ := Nat.mul_le_mul_left r hs
    rw [hl,mul_comm] at h₀
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right (q-p) (h₀.trans (Nat.le_mul_of_pos_left l (Nat.succ_pos l)))).trans_lt h.grid_gap.2
  have h₀ := far_q4 he hu hx.le
  rw [(h.exact_prefix he ho hl (by omega) (by decide : 0<4) hs).2.1] at h₀
  exact h₀.not_ge (early_q4 (long_gap h he).1 ht)

theorem odd_composite_far (h : Aligned n p q l V) (he : ¬Decrease n)
    (ho : ¬2∣l) (hc : ¬l.Prime) : 1250000<q-p := by
  have hl := h.limits.2.1
  obtain ⟨r,hd,hr₁,hlr⟩ := (Nat.not_prime_iff_exists_dvd_lt hl).mp hc
  obtain ⟨s,hs⟩ := hd
  have hs₁ : 1< s := by
    by_contra! hh
    have := Nat.mul_le_mul_left r hh
    rw [mul_one] at this
    omega
  by_cases hh : 4≤ s
  · exact odd_factor_four h he ho hs.symm hr₁ hh
  by_cases hh' : 4≤r
  · exact odd_factor_four h he ho ((mul_comm ..).trans hs.symm) hs₁ hh'
  have hr₂ : ¬2∣r := fun hv => ho (hv.trans ⟨s,hs⟩)
  have hs₂ : ¬2∣s := fun hv => ho (hv.trans ⟨r,hs.trans (mul_comm ..)⟩)
  exact False.elim (he (h.odd_square_decrease ho (r:=r) (by rw [sq,hs,show s=r by omega])))

end A211384Track20
#print axioms A211384Track20.far_q4
#print axioms A211384Track20.odd_factor_four
#print axioms A211384Track20.odd_composite_far
