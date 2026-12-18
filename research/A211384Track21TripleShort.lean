import A211384Track21TripleImprove
import A211384Track21TripleProduct

/-!
# The preceding factor of four is excluded as well
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19


set_option exponentiation.threshold 25000 in
theorem triple_mixed_short (he : ¬Decrease N) (hn : 4*n≤N) (hl : 1877990400+4*p≤n) :
    2^2676*a n < a (4*n-4*p) := by
  have h₀ := high_three_chain he (by omega : 3*n≤N) (by decide : 1<4890600) 7 (by omega)
  obtain ⟨j,hj,ha,hb⟩ := triple_cover (by decide : 0<2^7*4890600) (by omega : 0<n)
  have hu : 3*(j*(2^7*4890600))<4*n-4*p := by omega
  have h₁ := mono_product he (by decide : 0<3) (by decide : 1<2^7*4890600) hj
    (.inl (by decide)) (by rw [mul_assoc];omega)
  by_contra! hh
  have h₂ := (Nat.mul_le_mul h₁ (increasing.monotone ha)).trans_lt
    (by rw [←mult_eq];exact increasing hu)
  have hx := Nat.le_of_mul_le_mul_right (h₂.le.trans hh) (pos _ (by omega : 0<n))
  have hy' : mult 3 n≤2^2676 := by
    apply Nat.le_of_mul_le_mul_right _ (pos _ (by omega : 0<n))
    rw [←mult_eq]
    exact (increasing.monotone (by omega : 3*n≤4*n-4*p)).trans hh
  have h₃ := Nat.mul_le_mul hx (h₀.trans (Nat.pow_le_pow_left hy' 7))
  rw [←pow_succ',←scale_factor _ _ (by decide : 0<4890600)] at h₃
  have h₄ := increasing (show 357*4890600<3*2^7*4890600 by decide)
  rw [mult_eq 357 4890600,mult_eq (3*2^7) 4890600] at h₄
  have h₅ := (A211384Short.Mid.large_357.trans (Nat.lt_of_mul_lt_mul_right h₄)).trans_le h₃
  exact h₅.not_ge (by decide +kernel)

set_option exponentiation.threshold 5000 in
theorem First.mixed_double (h : First p q q) (hp : 3005≤p) (hq : p≤q) :
    1250000<q := by
  by_contra! hh
  have ho := h.mixed_repeat hp hq hh
  have hz := h.five_floor (by omega) hq
  have hz' := h.mixed_threshold (by omega) hq (by omega)
  have hd : 4∣q+1 := by omega
  have he : q*q-1=(q-1)*(q+1) := by
    rw [Nat.sub_mul,one_mul,mul_add,mul_one]
    omega
  have hw : 4*(q-1)∣q*q-1 := by rw [he,mul_comm 4];exact Nat.mul_dvd_mul_left _ hd
  obtain ⟨m,hm⟩ := hw
  have hp' := h.hp.eq_two_or_odd
  have h₁ := h.triple_smooth_bound h.hq (by omega) (by omega : 1<4*(q-1))
    ((mul_comm ..).trans hm.symm) (.inl (by omega))
  have hn : 4*(p*q)≤p*q*q := by rw [mul_comm 4];exact Nat.mul_le_mul_left _ (by omega)
  have hl : 1877990400+4*p≤p*q := by
    have h₀ := (by decide : 1877990400≤3005*624997).trans
      (Nat.mul_le_mul hp (by omega : 624997≤q-4))
    rw [Nat.mul_sub,mul_comm p 4] at h₀
    omega
  have h₂ := triple_mixed_short h.prior hn hl
  have hu : 4*(p*q)-4*p=p*(4*(q-1)) := by
    rw [mul_left_comm p 4,Nat.mul_sub p q 1,mul_one,Nat.mul_sub]
  rw [hu,mult_eq p (4*(q-1))] at h₂
  have h₃ := (increasing.monotone (by omega : 4*(q-1)≤5000000)).trans cap_five_million
  have h₄ := Nat.mul_le_mul h₁.le h₃
  have h₅ := Nat.le_mul_of_pos_right (mult p q) (pos _ h.hq.pos)
  rw [←mult_eq] at h₅
  have h₆ := Nat.mul_le_mul ((Nat.mul_le_mul_left 2 h₅)) (le_refl (2^2378))
  rw [mul_right_comm 2 (a (p*q))] at h₆
  exact h₂.not_ge ((h₄.trans h₆).trans (Nat.mul_le_mul_right _ (by decide +kernel : 2*2^2378≤2^2676)))

end A211384Track20
#print axioms A211384Track20.triple_mixed_short
#print axioms A211384Track20.First.mixed_double
