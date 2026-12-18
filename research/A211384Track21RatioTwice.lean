import A211384Track21RatioThree

/-!
# Two double multipliers force one of three exact identities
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


theorem First.paired_bound (h : First p q z) (hz : 26≤z)
    (hr : 2*upperG p q z≤factorG p q z) :
    2*(mult p (z-1)*a (z-1))*mult q (z-1)< mult p z*a z*mult q z := by
  have hz' := h.hz
  have h₀ := (h.earlier (by omega : 1<z-1) (by omega)).trans_lt
    (increasing (Nat.mul_lt_mul_of_pos_left (show z-1<z by omega)
      (Nat.mul_pos h.hp.pos h.hq.pos)))
  have h₁ := Nat.mul_lt_mul_of_pos_left h₀
    (Nat.mul_pos (by decide : 0<2) (upperG_pos h.hp.pos h.hq.pos (by omega : 0<z)))
  rw [←upperG_eq h.hp.pos h.hq.pos (by omega),←mul_assoc (2*upperG ..) (upperG ..)] at h₁
  have h₂ := h₁.trans_le (Nat.mul_le_mul_right (pairBase p q z) (Nat.mul_le_mul_right _ hr))
  rw [mul_comm (factorG ..) (upperG ..),mul_assoc (upperG ..),
    mul_comm (factorG ..) (pairBase ..),←pair_budget,mul_comm 2 (upperG ..),mul_assoc (upperG ..) 2] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_left h₂
  rw [rowProd,mul_right_comm (mult p (z-1)),←mul_assoc,mult_eq q z,
    mul_comm (mult q z),←mul_assoc (mult p z)] at h₃
  exact h₃

theorem First.base_close (h : First p q z) (hz : 26≤z)
    (hr : 2*upperG p q z≤factorG p q z)
    (hp : narrow p z) (hm : 2*M (p*z)≤a (p*z)) :
    mult q (z-1)*a (z-1)< mult q z*(a (z-1)+2) := by
  have hh := h.paired_bound hz hr
  have hu := narrow_round hz h.hp.one_lt hp hm
  have hw := Nat.mul_le_mul_right (a (z-1)+2) (show baseAt p z≤ mult p (z-1) from Nat.sub_le ..)
  have h₁ := hh.trans_le (Nat.mul_le_mul_right _
    (hu.le.trans (Nat.mul_le_mul_left _ hw)))
  rw [mul_assoc 2,mul_assoc 2, mul_assoc (mult p (z-1)),mul_assoc (mult p (z-1)),
    mul_comm (a (z-1)),mul_comm (a (z-1)+2)] at h₁
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left h₁)

theorem First.base_exact (h : First p q z) (hz : 26≤z)
    (hc : ¬z.Prime) (hn : ¬Bad z)
    (hr : 2*upperG p q z≤factorG p q z)
    (hp : narrow p z) (hq : narrow q z)
    (hm : 2*M (p*z)≤a (p*z)) :
    baseAt q z=mult q z := by
  have h₀ := h.base_close hz hr hp hm
  have h₁ := no_rise hz hc hn h.hq.one_lt hq
  have h₂ : mult q z<3*pitch q z := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a z)
    rw [←mult_eq,mul_assoc,pitch_eq h.hq.one_lt (by omega)]
    by_contra! hm'
    exact hn (h.swap.side_descent hz hc (by rwa [upperG,Nat.gcd_comm,←upperG,
      factorG,Nat.gcd_comm,←factorG]) hm' (narrow_small hz hq) hp).1
  apply le_antisymm _ h₁.1
  by_contra! hh
  have h₃ := Nat.le_of_dvd (Nat.sub_pos_of_lt hh)
    (Nat.dvd_sub baseAt_dvd (pitch_dvd h.hq.one_lt (by omega)))
  have h₄ := Nat.mul_le_mul_right (a (z-1))
    (show pitch q z+mult q z≤ mult q (z-1) by omega)
  have h₅ := Nat.mul_le_mul_left (pitch q z)
    (show 6≤a (z-1) from (by decide : 6≤a 4).trans (increasing.monotone (by omega)))
  rw [mul_add] at h₀
  rw [add_mul] at h₄
  omega

theorem First.twice_exact (h : First p q z) (hz : 26≤z)
    (hc : ¬z.Prime) (hn : ¬Bad z)
    (hr : 2*upperG p q z≤factorG p q z)
    (hp : narrow p z) (hq : narrow q z)
    (hm : 2*M (p*z)≤a (p*z)) (hm' : 2*M (q*z)≤a (q*z)) :
    ∃ j : ℕ, 0<j ∧ j≤3 ∧ a z=2*a (z-1)+j := by
  have hh := h.swap.base_exact hz hc hn (by rwa [upperG,Nat.gcd_comm,←upperG,
    factorG,Nat.gcd_comm,←factorG]) hq hp hm'
  have h₀ := narrow_round hz h.hp.one_lt hp hm
  rw [hh,mul_left_comm 2] at h₀
  have h₁ := Nat.lt_of_mul_lt_mul_left h₀
  have h₂ := ((h.ratio_descent hz hc hr hp hq).resolve_left fun hv => hn hv.1).2.1
  exact ⟨a z-2*a (z-1),by omega,by omega,by omega⟩

end A211384Track20
#print axioms A211384Track20.First.paired_bound
#print axioms A211384Track20.First.base_close
#print axioms A211384Track20.First.base_exact
#print axioms A211384Track20.First.twice_exact
