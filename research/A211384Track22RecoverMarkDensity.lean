import A211384Track22RecoverMarkPopulation

/-!
# A lower bound on the number of available primes using the binary logarithm
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

theorem ap_one (hp : p ≤ z) (hp' : 0 < p) :
    Real.log p ≤ ((Nat.log 2 z+1 : ℕ) : ℝ) := by
  have hx := hp.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) z)
  have hy : (p:ℝ) ≤ 2^(Nat.log 2 z+1) := by exact_mod_cast hx.le
  refine (Real.log_le_log (by positivity) hy).trans ?_
  rw [Real.log_pow]
  have hh : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) hh

theorem ap_count {m : ℕ} (hm : 0 < m) (hc : c.Coprime m) :
    ∀ᶠ z : ℕ in atTop, z < 60*m.totient * #(apBand m c z)*(Nat.log 2 z+1) := by
  filter_upwards [ap_mass hm hc,eventually_ge_atTop 50] with z hz hz'
  have hh (p) (hp : p ∈ apBand m c z) : Real.log p ≤ ((Nat.log 2 z+1 : ℕ) : ℝ) := by
    obtain ⟨_,hl,hp',_⟩ := ap_position hz' hp
    exact ap_one (by omega) hp'.pos
  have hg := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul] at hg
  have hs := hz.trans_le (mul_le_mul_of_nonneg_left hg (by positivity))
  rw [←mul_assoc] at hs
  exact_mod_cast hs

def markPrimes (z p : ℕ) :=
    p.Prime ∧ p%9=7 ∧ (2*z+2)/3 < p ∧ 4*p+2 ≤ 3*z

theorem ap_hit {m : ℕ} (hz : 50 ≤ z) (hm : 9 ∣ m) (hc : c%9=7)
    (hp : p ∈ apBand m c z) : markPrimes z p := by
  obtain ⟨ha,hb,hp',he⟩ := ap_position hz hp
  exact ⟨hp',(he.of_dvd hm).trans (by exact hc : c ≡ 7 [MOD 9]),ha,hb⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.ap_one
#print axioms A211384Rounding.LastFall.ap_count
#print axioms A211384Rounding.LastFall.ap_hit
