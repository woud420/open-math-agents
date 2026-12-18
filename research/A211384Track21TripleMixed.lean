import A211384Track21TripleResidue
import A211384Track21GcdAligned

/-!
# A stronger band from seven doublings followed by one tripling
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
theorem triple_mixed (he : ¬Decrease N) (hn : 4*n≤N) (hl : 1877990400≤n) :
    2^2676< mult 4 n := by
  have h₀ := high_three_chain he (by omega : 3*n≤N) (by decide : 1<4890600) 7 (by omega)
  have h₁ := high_four_triple he hn (by decide : 1<2^7*4890600) (by omega)
  have h₂ := Nat.mul_le_mul h₁.le (h₀.trans
    (Nat.pow_le_pow_left (by
      apply Nat.le_of_mul_le_mul_right _ (pos _ (by omega : 0<n))
      rw [←mult_eq,←mult_eq]
      exact increasing.monotone (by omega)) 7 : mult 3 n^7≤ mult 4 n^7))
  rw [←pow_succ',←scale_factor _ _ (by decide : 0<4890600)] at h₂
  have h₃ := increasing (show 357*4890600<3*2^7*4890600 by decide)
  rw [mult_eq 357 4890600,mult_eq (3*2^7) 4890600] at h₃
  have h₄ := (A211384Short.Mid.large_357.trans (Nat.lt_of_mul_lt_mul_right h₃)).trans_le h₂
  by_contra! h
  exact h₄.not_ge ((Nat.pow_le_pow_left h 8).trans (by decide +kernel))

set_option exponentiation.threshold 5000 in
theorem triple_mixed_band (he : ¬Decrease N) (hz : 625000<z) (hp : 3005≤p)
    (hn : 4*(p*z)≤N) (ha : 4*z≤t) (hb : t≤5000000) :
    2*mult p z < mult p t := by
  have ht : 1877990400≤p*z := (by decide : 1877990400≤3005*625000).trans
    (Nat.mul_le_mul hp (by omega))
  have hx := triple_mixed he hn ht
  have h₀ := ((increasing.monotone hb).trans cap_five_million)
  have h₁ := Nat.mul_le_mul_left 4 h₀
  have h₂ := (h₁.trans (by decide +kernel : 4*2^2378≤2^2676)).trans_lt hx
  have h₃ := Nat.mul_lt_mul_of_pos_right h₂ (pos _ (by omega : 0<p*z))
  rw [←mult_eq,mul_left_comm 4 p] at h₃
  have h₄ := h₃.trans_le (increasing.monotone (Nat.mul_le_mul_left p ha))
  rw [mult_eq p t,mul_right_comm 4] at h₄
  have h₅ := Nat.lt_of_mul_lt_mul_right h₄
  have h₆ := Nat.le_mul_of_pos_right (mult p z) (pos _ (by omega : 0<z))
  rw [←mult_eq] at h₆
  omega

theorem First.mixed_excluded (h : First p q z) (hz : z.Prime)
    (hp : 3005≤p) (hq : p≤q) (hl : 25000≤q)
    (ha : 4*z≤t) (hb : t≤5000000) :
    ¬ t∣q*z-1 := by
  rintro ⟨m,hm⟩
  have h₀ := h.four_threshold (by omega) hq hl
  have h₁ := triple_mixed_band h.prior h₀ hp
    (by rw [←mul_assoc,mul_comm 4 p];exact Nat.mul_le_mul_right z (Nat.mul_le_mul_left _ (by omega))) ha hb
  have ho := h.hp.eq_two_or_odd
  exact h₁.not_ge (h.triple_smooth_bound hz (by omega) (by omega)
    ((mul_comm ..).trans hm.symm) (.inl (by omega))).le

end A211384Track20
#print axioms A211384Track20.triple_mixed
#print axioms A211384Track20.triple_mixed_band
#print axioms A211384Track20.First.mixed_excluded
