import A211384TightNineteen
import A211384TightSupply
import A211384TightSeeds

/-!
# A concrete lower power bound

For m = floor(n / 97470), choose enough primes in a short subinterval
of (210m,270m]. The index 361 gain gives a factor 1,206,577,273 over
an index ratio less than 465. This beats the exponent 17/5.
-/

namespace A211384Product
open Finset SuperGrowth OMA.S_oeis_a211384

theorem power_step {n : ℕ} (hn : 10^18 ≤ n) :
    ∃ u, 945≤u ∧ u<n ∧ n≤465*u ∧ 1206577273*a u ≤ a n := by
  let m := n/97470
  have hm : 10^13≤m := by unfold m;omega
  obtain ⟨u,v,S,hu,huv,hv,hw,hcard,hS⟩ := supply hm
  have hx := nineteen (by omega : 2≤u) huv hw hS
  rw [min_eq_left (by omega : 1206577273 ≤ #S+2)] at hx
  refine ⟨u,?_,?_,?_,hx.trans (increasing.monotone ?_)⟩ <;> unfold m at * <;> omega

theorem power {n : ℕ} (hn : 945≤n) : n^17 < (a n)^5 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n (10^18) with h|h
    · exact initial hn h
    obtain ⟨u,hu,hu',hu'',hx⟩ := power_step h.le
    calc
      n^17 ≤ (465*u)^17 := Nat.pow_le_pow_left hu'' _
      _ = 465^17*u^17 := by rw [mul_pow]
      _ < 1206577273^5 * a u^5 := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
        (by norm_num) (ih u hu' hu) (Nat.zero_le _) (by positivity)
      _ ≤ (a n)^5 := by rw [←mul_pow];exact Nat.pow_le_pow_left hx _

end A211384Product

#print axioms A211384Product.power_step
#print axioms A211384Product.power
