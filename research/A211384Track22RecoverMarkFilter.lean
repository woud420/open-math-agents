import A211384Track22RecoverMarkHeight

/-!
# Polynomial powers of the logarithm cost less than the doubling record
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter

theorem mark_log_eventually (c k : ℕ) :
    ∀ᶠ z : ℕ in atTop, c*(Nat.log 2 z+1)^k < z := by
  have he := (tendsto_pow_const_div_const_pow_of_one_lt k
    (by norm_num : (1:ℝ)<2)).const_mul ((2:ℝ)*c)
  rw [mul_zero] at he
  obtain ⟨u,hu⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ)<1)))
  filter_upwards [eventually_ge_atTop (2^u)] with z hz
  have hh := Nat.le_log_of_pow_le (by decide : 1 < 2) hz
  have hi := hu (Nat.log 2 z+1) (by omega)
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hi
  have hg : 2*c*(Nat.log 2 z+1)^k < 2^(Nat.log 2 z+1) := by exact_mod_cast hi
  rw [Nat.pow_succ',Nat.mul_assoc] at hg
  exact (Nat.lt_of_mul_lt_mul_left hg).trans_le
    (Nat.pow_log_le_self _ (Nat.ne_of_gt ((Nat.two_pow_pos u).trans_le hz)))

theorem abovePower.eventually : ∀ᶠ z : ℕ in atTop, abovePower ((2*z+2)/3) := by
  have hg (t : ℕ) : ∀ᶠ z : ℕ in atTop, t ≤ Nat.log 2 ((2*z+2)/3) := by
    filter_upwards [eventually_ge_atTop (3*2^t)] with z hz
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
  exact hg _

theorem mark_poly_cost (c k : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ n x y, FirstTie n z x y →
      ∀ i, (2*z+2)/3 ≤ i → 2*i < n → c*(Nat.log 2 z+1)^k ≤ Q 2 i := by
  filter_upwards [abovePower.eventually,
    mark_log_eventually (3*c^4352) (k*4352)] with z hz hh
  intro n x y h i hi hn
  have he := h.polynomial (hz.up hi) hn
  have aux {e r t : ℕ} (h : 3*c^e*r^(k*e) < z) (hh : i < t^e) (he : e ≠ 0) :
      c*r^k ≤ t := by
    rw [Nat.mul_assoc,Nat.pow_mul,←Nat.mul_pow] at h
    exact (Nat.pow_le_pow_iff_left he).mp (by omega)
  exact aux hh he (by decide)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.mark_log_eventually
#print axioms A211384Rounding.LastFall.abovePower.eventually
#print axioms A211384Rounding.LastFall.mark_poly_cost
