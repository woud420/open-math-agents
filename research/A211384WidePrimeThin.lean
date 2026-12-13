import A211384WidePrimeSmooth

/-!
# Removing an exceptional set of cofactors

Among p consecutive integers, all but at most 4p/m have
gcd(n,lcm(1,...,R))≤R^m. Consequently the same common multiple
can replace all divisor indices through R without exceeding R^m.
-/

namespace A211384Wide
open Filter Finset
set_option maxHeartbeats 1800000

def thick (b p R m : ℕ) :=
  (Ico b (b+p)).filter (fun n => R^m<smoothPart n R)

theorem thick_card {b p R m : ℕ} (hb : 0<b) (hR : 1<R) (hp : R≤p) :
    #(thick b p R m)*m ≤ 4*p := by
  have h₀ := smooth_total hb (show 0<R by omega) hp
  have h₁ : ∑ n∈thick b p R m, Real.log (smoothPart n R) ≤ 4*p*Real.log R :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ =>
      Real.log_nonneg (by exact_mod_cast (smooth_pos n R)))).trans h₀
  have h₂ : ∑ _n∈thick b p R m, Real.log ((R:ℝ)^m) ≤ 4*p*Real.log R := by
    apply le_trans _ h₁
    apply sum_le_sum
    intro n hn
    have h := (mem_filter.mp hn).2
    exact Real.log_le_log (by positivity) (by exact_mod_cast h.le)
  rw [sum_const,nsmul_eq_mul,Real.log_pow,←mul_assoc] at h₂
  exact_mod_cast le_of_mul_le_mul_right h₂ (Real.log_pos (by exact_mod_cast hR))

theorem small_divisor {n d R : ℕ} (hn : 0<n) (hd : d∣n) (hd' : d≤R) :
    d∣smoothPart n R :=
  Nat.dvd_gcd hd (Finset.dvd_lcm (f:=id)
    (mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hn,hd'⟩))

#print axioms thick_card
end A211384Wide
