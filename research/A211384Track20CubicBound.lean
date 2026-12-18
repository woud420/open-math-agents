import A211384Track20CubicLeft

/-!
# Combining the two cubic estimates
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
variable {G h W Y F A b c f U S V X : ℕ}
variable {R : ℕ} {σ : ℤ}

namespace Eighth
variable (a : Eighth A U S W G c m R σ)
include a
theorem cubic : W^3<R^7*G := by
  obtain ⟨hu₀,_,hg⟩ := a.size
  have hr := a.hr
  by_cases hw : R≤W
  case neg =>
    have h₀ := Nat.pow_lt_pow_left (lt_of_not_ge hw) (by decide : 3≠0)
    have h₁ := Nat.pow_le_pow_right hr (by decide : 3≤7)
    exact h₀.trans_le (h₁.trans (Nat.le_mul_of_pos_right _ hg))
  obtain ⟨i,hi⟩ := a.pu
  obtain ⟨j,hj⟩ := a.ps
  rcases le_total i j with h|h
  · obtain ⟨V,hv⟩ := (show U∣S by rw [hi,hj];exact pow_dvd_pow _ h)
    exact a.cubic_right hw hv
  obtain ⟨V,hv⟩ := (show S∣U by rw [hi,hj];exact pow_dvd_pow _ h)
  exact a.cubic_left hw hv

end Eighth

end A211384Track20
#print axioms A211384Track20.Eighth.cubic
