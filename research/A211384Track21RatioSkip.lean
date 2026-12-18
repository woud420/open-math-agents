import A211384Track21RatioModuli

/-!
# A common divisor can replace the interior bound on one side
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


/-- The last multiple before a(pz) cannot be strictly inside a short
interval if the left endpoint and the modulus have a common divisor. -/
theorem block_skip (hz : 3≤z) (hp : 1<p)
    (hd : d∣M (p*z)) (he : d∣a (p*(z-1))) (hi : beforeLast p z<d) :
    a (p*z)≤a (p*(z-1))+M (p*z) := by
  have hl := Nat.le_mul_of_pos_left z (show 0<p by omega)
  have h₀ := greedy (p*z) (by omega)
  have h₁ := hd.trans (modulus_dvd (show 3≤p*z by omega))
  by_contra! hh
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) (Nat.dvd_sub h₁ (dvd_add he hd))
  unfold beforeLast at hi
  omega

theorem First.skip_rise (h : First p q z) (hz : 3≤z)
    (hr : 2*upperG p q z≤factorG p q z)
    (hm : a (p*z)≠M (p*z))
    (hd : d∣M (p*z)) (he : d∣a (p*(z-1))) (hi : beforeLast p z<d) :
    mult q (z-1)< mult q z := by
  have hl := Nat.le_mul_of_pos_left z h.hp.pos
  have hh := block_skip hz h.hp.one_lt hd he hi
  by_contra! hw
  have hv := h.ratio_row (by omega : 1<z-1) (by omega) hw hr
  rw [←mult_eq,←mult_eq] at hv
  obtain ⟨r,h₀⟩ := modulus_dvd (show 3≤p*z by omega)
  have hp := pos _ (show 0<p*z by omega)
  rw [h₀] at hp hm hh hv
  have := Nat.pos_of_mul_pos_left hp
  have hr₀ : 2≤r := by
    by_contra! hg
    simp [show r=1 by omega] at hm
  have := Nat.mul_le_mul_left (M (p*z)) hr₀
  omega

theorem First.skip_descent (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hr : 2*upperG p q z≤factorG p q z)
    (hm : a (p*z)≠M (p*z))
    (hd : d∣M (p*z)) (he : d∣a (p*(z-1))) (hi : beforeLast p z<d)
    (hq : narrow q z) :
    Bad z ∧ Earlier (p*q*z) := by
  rw [mul_comm p q]
  exact h.swap.from_one_interior hz hc (h.skip_rise (by omega) hr hm hd he hi) hq

theorem First.binary_skip (h : First 2 q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hr : 2*upperG 2 q z≤factorG 2 q z)
    (hm : a (2*z)≠M (2*z)) (hi : (2*z-1).Prime) (hq : narrow q z) :
    Bad z ∧ Earlier (2*q*z) := by
  apply h.skip_descent hz hc hr hm (d:=a 2) _ (term_dvd (dvd_mul_right 2 _)) _ hq
  · exact Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_right ..,by omega⟩)
  unfold beforeLast
  rw [OMA.A211384.prime_increment _ (by omega) hi,show 2*z-1-1=2*(z-1) by omega]
  have : a 2=3 := by decide
  omega

end A211384Track20
#print axioms A211384Track20.block_skip
#print axioms A211384Track20.First.skip_rise
#print axioms A211384Track20.First.skip_descent
#print axioms A211384Track20.First.binary_skip
