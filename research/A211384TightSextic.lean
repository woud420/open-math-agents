import A211384TightSupply
import A211384TightProduct
import A211384TightSexticSeeds

/-!
# Effective sextic growth for every index at least 23940

Every sufficiently late interval (210m,270m] contains more than
31,000^6 primes. Since a(23940) exceeds the same threshold, the
product bound pays for the sixth power of the index ratio.
-/

noncomputable section
namespace A211384Product.Sextic
open Finset Real Chebyshev SuperGrowth OMA.S_oeis_a211384

private theorem logbound {m : ℝ} (hm : 10^30 ≤ m) :
    log (270*m) ≤ m/10^27 := by
  have hx : 0<m := by linarith
  have he : 270*m ≤ (2:ℝ)^110*(m/10^30) := by linarith
  apply (log_le_log (by positivity) he).trans
  rw [log_mul (by norm_num) (by positivity),log_pow]
  norm_num
  linarith [log_two_lt_d9,log_le_sub_one_of_pos (show 0<m/10^30 by positivity)]

theorem power_step {n : ℕ} (hn : 10^37 ≤ n) :
    ∃ u, 23940≤u ∧ u<n ∧ n≤31000*u ∧ 31000^6*a u ≤ a n := by
  let m := n/6463800
  have hm : 10^30≤m := by unfold m;omega
  have hl : log (270*(m:ℝ)) ≤ m/↑((10:ℕ)^27) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact logbound (m:=(m:ℝ)) (by exact_mod_cast hm)
  have h₀ := bulk_count (by omega : 10^13≤m) (by norm_num) hl
  have h₁ := bound (by decide : 0<23940) (by omega : 2≤210*m)
    (by omega : 210*m≤270*m)
    (S := (Ioc (210*m) (270*m)).filter Nat.Prime)
    (fun t ht => ⟨(mem_filter.mp ht).2,mem_Ioc.mp (mem_filter.mp ht).1⟩)
  have h₂ := le_min amplifier (show 31000^6 ≤
    #((Ioc (210*m) (270*m)).filter Nat.Prime)+23940 by omega)
  refine ⟨210*m,?_,?_,?_,(Nat.mul_le_mul_right _ h₂).trans
    (h₁.trans (increasing.monotone ?_))⟩ <;> unfold m at * <;> omega

theorem power {n : ℕ} (hn : 23940≤n) : n^6 < a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n (10^37) with h|h
    · exact initial hn h
    obtain ⟨u,hu,hu',hu'',hx⟩ := power_step h.le
    calc
      n^6 ≤ (31000*u)^6 := Nat.pow_le_pow_left hu'' _
      _ = 31000^6*u^6 := by rw [mul_pow]
      _ < 31000^6 * a u := Nat.mul_lt_mul_of_pos_left (ih u hu' hu) (by positivity)
      _ ≤ _ := hx

end A211384Product.Sextic
#print axioms A211384Product.Sextic.power_step
#print axioms A211384Product.Sextic.power
