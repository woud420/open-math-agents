import A211384TriOnly
import A211384EdgeUnaligned

/-!
# Exact quotient loss at two distinct prime bases
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

open A211384Drop A211384Global

variable {p q z n N : ℕ}

/-- Both prime bases may occur with arbitrary positive multiplicities. -/
def TwoBases (p q z : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ 0 < z ∧ ∀ r : ℕ, r.Prime → r∣z → r=p ∨ r=q

theorem TwoBases.exact_lcm (h : TwoBases p q z) :
    M (p*q*z)=(a (p*z)).lcm (a (q*z)) := by
  obtain ⟨hp,hq,hz,hw⟩ := h
  have h₁ := Nat.mul_pos hp.pos hz
  have h₂ := Nat.mul_pos hq.pos hz
  have h₃ : p*q*z=q*(p*z) := by ring
  have h₄ : p*q*z=p*(q*z) := by ring
  apply Nat.dvd_antisymm
  · apply from_cofactors (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hz)
    intro r hr
    obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hr
    have hr' : r=p ∨ r=q := by
      rcases hr.dvd_mul.mp hd with hh|hh
      · exact (hr.dvd_mul.mp hh).imp
          (Nat.prime_dvd_prime_iff_eq hr hp).mp (Nat.prime_dvd_prime_iff_eq hr hq).mp
      exact hw r hr hh
    rcases hr' with rfl|rfl
    · rw [h₄,Nat.mul_div_cancel_left _ hp.pos]
      exact Nat.dvd_lcm_right ..
    rw [h₃,Nat.mul_div_cancel_left _ hq.pos]
    exact Nat.dvd_lcm_left ..
  apply Nat.lcm_dvd
  · rw [h₃]
    exact Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_left ..,by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt h₁⟩)
  rw [h₄]
  exact Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_left ..,by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt h₂⟩)

theorem TwoBases.cross (h : TwoBases p q z) (ha : a (p*q*z)=M (p*q*z)) :
    (mult p z).gcd (mult q z)*mult p (q*z)=mult p z := by
  have hz := h.2.2.1
  have hq := h.2.1
  rw [h.exact_lcm,mult_eq p z,mult_eq q z,Nat.lcm_mul_right,mul_assoc p q z,
    mult_eq p (q*z),mult_eq q z,←mul_assoc] at ha
  have he := Nat.eq_of_mul_eq_mul_right (pos _ hz) ha
  apply Nat.eq_of_mul_eq_mul_right (hq.pos.trans_le (mult_lower hz q))
  rw [mul_assoc,he,Nat.gcd_mul_lcm]

theorem TwoBases.obstruction (h : TwoBases p q z) (ha : a (p*q*z)=M (p*q*z)) :
    mult p (q*z) < mult p z ∨
    ((mult p z).Coprime (mult q z) ∧ mult p (q*z)=mult p z) := by
  have h₀ := h.cross ha
  have h₁ := h.1.pos.trans_le (mult_lower h.2.2.1 p)
  have h₂ := Nat.pos_of_mul_pos_left (h₀.symm ▸ h₁ : 0 < (mult p z).gcd (mult q z)*mult p (q*z))
  by_cases h' : (mult p z).Coprime (mult q z)
  · rw [h'.gcd_eq_one,one_mul] at h₀
    exact .inr ⟨h',h₀⟩
  have hh : 1 < (mult p z).gcd (mult q z) :=
    lt_of_le_of_ne (Nat.gcd_pos_of_pos_left _ h₁) (fun he => h' he.symm)
  exact .inl ((show mult p (q*z) < (mult p z).gcd (mult q z)*mult p (q*z) by
    simpa using Nat.mul_lt_mul_of_pos_right hh h₂).trans_eq h₀)

end A211384Edge
#print axioms A211384Edge.TwoBases.exact_lcm
#print axioms A211384Edge.TwoBases.cross
#print axioms A211384Edge.TwoBases.obstruction
