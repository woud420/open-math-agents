import A211384Track21RatioResidue

/-!
# Upper bounds for both quotients without a rise hypothesis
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


/-- The greatest possible side quotient using the minimum permitted base step. -/
def ceilingAt (p z d : ℕ) :=
  (a (p*z-1)/(pitch p z*(a (z-1)+clearance z d))+1)*pitch p z

theorem clearance_min (hz : 26≤z) (hc : ¬z.Prime) (hn : ¬Bad z) (hd : d∣a z) :
    a (z-1)+clearance z d≤a z := by
  have hh := increasing (show z-1<z by omega)
  by_contra! h
  exact hn ⟨by omega,hc,by omega,by omega,clearance_step (by omega) hd (by omega)⟩

theorem ceilingAt_bound (hp : 1<p) (hz : 26≤z) (hc : ¬z.Prime)
    (hn : ¬Bad z) (hd : d∣a z) : mult p z≤ceilingAt p z d := by
  have hl := Nat.le_mul_of_pos_left z (show 0<p by omega)
  have hh := greedy (p*z) (by omega)
  obtain ⟨k,hk⟩ := pitch_dvd hp (by omega : 3≤z)
  rw [mul_comm (pitch ..)] at hk
  have h₁ : a (p*z)=k*M (p*z) := by rw [mult_eq,hk,mul_assoc,pitch_eq hp (by omega)]
  have h₂ : (k-1)*M (p*z)≤a (p*z-1) := by rw [Nat.sub_mul,one_mul];omega
  have h₃ := Nat.mul_le_mul_left (pitch p z) (clearance_min hz hc hn hd)
  rw [pitch_eq hp (by omega)] at h₃
  have hu := modulus_pos (show 3≤p*z by omega)
  rw [←pitch_eq hp (by omega)] at hu
  have hv := Nat.mul_pos (Nat.pos_of_mul_pos_right hu)
    (show 0<a (z-1)+clearance z d by have := pos _ (show 0<z-1 by omega);omega)
  have hw := (Nat.le_div_iff_mul_le hv).mpr ((Nat.mul_le_mul_left (k-1) h₃).trans h₂)
  rw [hk,ceilingAt]
  exact Nat.mul_le_mul_right _ (by omega)

theorem First.reserve (h : First p q z) (hz : 3≤z) :
    factorG p q z*(rowProd p q (z-1)*a (z-1)+a (p*q)) ≤
    upperG p q z*(mult p z*mult q z*a z) := by
  have h₁ := h.earlier (by omega : 1<z-1) (by omega)
  have h₂ := row_width (Nat.mul_pos h.hp.pos h.hq.pos) (show z-1≤z by omega)
  rw [show z-(z-1)=1 by omega,one_mul] at h₂
  have h₃ := Nat.mul_le_mul_left (factorG p q z) ((Nat.add_le_add_right h₁ _).trans h₂)
  have he : mult p z*mult q z*a z=factorG p q z*pairBase p q z := by
    rw [pairBase_eq,←mul_assoc (factorG ..),factorG,factorL,Nat.gcd_mul_lcm]
  rw [he,mul_left_comm (upperG ..),upperG_eq h.hp.pos h.hq.pos (by omega)]
  exact h₃

theorem First.ceiling_descent (h : First p q z)
    (hz : 26≤z) (hc : ¬z.Prime) (hd : d∣a z)
    (hi : upperG p q z*(ceilingAt p z d*ceilingAt q z d*(a (z-1)+M z)) <
      factorG p q z*(rowProd p q (z-1)*a (z-1)+a (p*q))) :
    Bad z ∧ Earlier (p*q*z) := by
  have hb : Bad z := by
    by_contra hn
    have hp := ceilingAt_bound h.hp.one_lt hz hc hn hd
    have hq := ceilingAt_bound h.hq.one_lt hz hc hn hd
    have ha : a z≤a (z-1)+M z := by have := greedy z (by omega);omega
    exact hi.not_ge ((h.reserve (by omega)).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hp hq) ha)))
  have h₀ : 1<p*q := h.hp.one_lt.trans_le (Nat.le_mul_of_pos_right p h.hq.pos)
  exact ⟨hb,z,by simpa using Nat.mul_lt_mul_of_pos_right h₀ (show 0<z by omega),hb⟩

end A211384Track20
#print axioms A211384Track20.clearance_min
#print axioms A211384Track20.ceilingAt_bound
#print axioms A211384Track20.First.reserve
#print axioms A211384Track20.First.ceiling_descent
