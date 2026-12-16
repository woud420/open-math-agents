import A211384UniversalRows
import A211384UniversalRaised
import A211384UniversalDescent
import A211384UniversalEdge

/-!
# Quantitative restrictions on an unaligned jump
-/
namespace A211384Universal.Budget
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Edge
open A211384GreedyTable.Fifth A211384Global
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {x y p q z n : ℕ}

theorem semiprime (hp : p.Prime) (hq : q.Prime) (hp' : 4≤p)
    (hl : 5000000 < p*q) (hu : p*q≤2^128) (he : a (p*q)=M (p*q)) : 1139<p := by
  by_contra! h
  have h₀ : 600≤q := by
    by_contra! hq'
    have := Nat.mul_le_mul h (show q≤599 by omega)
    omega
  have h₁ : TwoBases p q 1 := by
    refine ⟨hp,hq,by decide,fun r hr hd => ?_⟩
    exact (hr.not_dvd_one hd).elim
  have ht := strict_reset h₁ hp' (by simpa) (by simpa) (.inl ⟨rfl,h⟩)
  rw [mul_one,he] at ht
  omega

theorem unaligned_lower (hl : x*y≤n) (hu : x*y≤2^128) (hx : 1≤x) (hy : 1≤y)
    (hc : x≤1763 ∨ y≤1763) :
    (a x).lcm (a y) ∣ a n → ∃ b, a n=(a x).lcm (a y)*b ∧ (a x).gcd (a y)<2*b := by
  rintro ⟨b,hb⟩
  refine ⟨b,hb,?_⟩
  have hs : a x*a y < 2*a (x*y) := by
    rcases hc with h|h
    · exact product hx hy hu h
    rw [mul_comm x y,mul_comm (a x)]
    exact product hy hx ((mul_comm ..).le.trans hu) h
  have h₀ := hs.trans_le (Nat.mul_le_mul_left _ (increasing.monotone hl))
  rw [←Nat.gcd_mul_lcm (a x) (a y),hb,mul_comm ((a x).lcm (a y)),←mul_assoc] at h₀
  exact Nat.lt_of_mul_lt_mul_right h₀

end A211384Universal.Budget
#print axioms A211384Universal.Budget.semiprime
#print axioms A211384Universal.Budget.unaligned_lower
#print axioms A211384Universal.Budget.edge_descent
#print axioms A211384Universal.Budget.no_raised
#print axioms A211384Universal.Budget.small_prime
#print axioms A211384Universal.Budget.corner
