import A211384SixthCarrier

/-!
# Consequences of close bases for common divisors

Write Sᵢ for the two carriers. Every common divisor of U₁V₁ and U₂V₂
divides gcd(S₁,S₂)⁶. This gives a bound on the entire gcd as well as
its radical. At multiplier distance two, the middle integer itself
divides the two carriers, so the bases have a power-sized gap.
-/

namespace A211384ABC.Twisted
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2700000

variable {H X D A B c f J Z N G K u v : ℕ}

private theorem powers_gcd {s a b : ℕ} (ha : 0<a) (hb : 0<b)
    (h₁ : s ∣ a^6) (h₂ : s ∣ b^6) : s ∣ (a.gcd b)^6 := by
  have hs := Nat.pos_of_dvd_of_pos h₁ (pow_pos ha 6)
  have hg := Nat.gcd_pos_of_pos_left b ha
  have h₃ := (Nat.factorization_le_iff_dvd hs.ne' (pow_pos ha 6).ne').mpr h₁
  have h₄ := (Nat.factorization_le_iff_dvd hs.ne' (pow_pos hb 6).ne').mpr h₂
  apply (Nat.factorization_le_iff_dvd hs.ne' (pow_pos hg 6).ne').mp
  rw [Nat.factorization_pow,Nat.factorization_gcd ha.ne' hb.ne']
  rw [Nat.factorization_pow] at h₃ h₄
  intro r
  specialize h₃ r
  specialize h₄ r
  simp only [Finsupp.smul_apply,smul_eq_mul,Finsupp.inf_apply] at h₃ h₄ ⊢
  omega


private theorem bases {s : ℕ} (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hx : X<Z)
    (hl : 10000*L 2≤L H) (hl' : 10000*L 2≤L J)
    (ht : (heightThreshold (1/10000) : ℝ) ≤ L H)
    (hx₁ : 999*L H < 334*L X) (hx₂ : 332*L X < 1000*L H)
    (hz₁ : 999*L J < 334*L Z) (hz₂ : 332*L Z < 1000*L J)
    (hs : s ∣ ((X-1)*H+1)*(X*H+1)) (hs' : s ∣ ((Z-1)*J+1)*(Z*J+1)) :
    35*L s < 210*L (Z-X)+6*(L H+L J) ∧
    35*L (radical s) < 35*L (Z-X)+L H+L J := by
  have h₀ := base_gap p q hx hl hl' ht hx₁ hx₂ hz₁ hz₂
  have h₁ := powers_gcd p.carrier_pos q.carrier_pos (hs.trans p.raw_cover) (hs'.trans q.raw_cover)
  have h₂ := Nat.gcd_pos_of_pos_left (carrier J G K u v) p.carrier_pos
  have h₃ := lmono (Nat.pos_of_dvd_of_pos h₁ (pow_pos h₂ 6))
    (Nat.le_of_dvd (pow_pos h₂ 6) h₁)
  have h₄ := rad_mono (pow_pos h₂ 6) h₁
  rw [lpow] at h₃
  rw [rad_pow _ (by decide)] at h₄
  norm_num at h₃
  constructor <;> linarith only [h₀,h₃,h₄,rad_le h₂]

theorem raw_gcd (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hx : X<Z)
    (hl : 10000*L 2≤L H) (hl' : 10000*L 2≤L J)
    (ht : (heightThreshold (1/10000) : ℝ) ≤ L H)
    (hx₁ : 999*L H < 334*L X) (hx₂ : 332*L X < 1000*L H)
    (hz₁ : 999*L J < 334*L Z) (hz₂ : 332*L Z < 1000*L J) :
    let g := (((X-1)*H+1)*(X*H+1)).gcd (((Z-1)*J+1)*(Z*J+1))
    35*L g < 210*L (Z-X)+6*(L H+L J) ∧
      35*L (radical g) < 35*L (Z-X)+L H+L J :=
  bases p q hx hl hl' ht hx₁ hx₂ hz₁ hz₂ (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)

theorem middle (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hx : X<Z) (hj : H+2=J ∨ J+2=H)
    (hl : 10000*L 2≤L H) (hl' : 10000*L 2≤L J)
    (ht : (heightThreshold (1/10000) : ℝ) ≤ L H)
    (hx₁ : 999*L H < 334*L X) (hx₂ : 332*L X < 1000*L H)
    (hz₁ : 999*L J < 334*L Z) (hz₂ : 332*L Z < 1000*L J) :
    H^9 < (Z-X)^10 ∧ J^9 < (Z-X)^10 := by
  let t := min H J+1
  have h₁ : t ∣ carrier H A B c f ∧ t ∣ carrier J G K u v := by
    unfold carrier t
    rcases hj with hj|hj
    · rw [min_eq_left (by omega : H≤J),show J-1=H+1 by omega]
      exact ⟨dvd_mul_of_dvd_left (dvd_mul_left ..) _,
        dvd_mul_of_dvd_left (dvd_mul_right ..) _⟩
    rw [min_eq_right (by omega : J≤H),show H-1=J+1 by omega]
    exact ⟨dvd_mul_of_dvd_left (dvd_mul_right ..) _,
      dvd_mul_of_dvd_left (dvd_mul_left ..) _⟩
  have h₂ := lmono (show 0<t by unfold t;omega) (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ p.carrier_pos) (Nat.dvd_gcd h₁.1 h₁.2))
  have h₃ := base_gap p q hx hl hl' ht hx₁ hx₂ hz₁ hz₂
  have h₄ := lmono (Nat.lt_trans Nat.zero_lt_one p.hh) (show H ≤ 2*t by unfold t;omega)
  have h₅ := lmono (Nat.lt_trans Nat.zero_lt_one q.hh) (show J ≤ 2*t by unfold t;omega)
  rw [lmul (by decide) (show 0<t by unfold t;omega)] at h₄ h₅
  constructor <;> by_contra! h <;>
    have h₆ := lmono (pow_pos (Nat.sub_pos_of_lt hx) 10) h <;>
    rw [lpow,lpow] at h₆ <;> norm_num at h₆ <;>
    linarith only [hl,hl',h₂,h₃,h₄,h₅,h₆,lpos p.hh,lpos q.hh]

private theorem strip {s E W : ℕ} (hs : 0<s) (hd : s ∣ E*W) :
    s/s.gcd E ∣ W := by
  have hg := Nat.gcd_pos_of_pos_left E hs
  have h₀ : s/s.gcd E ∣ E/s.gcd E*W := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
    exact hd
  exact (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left h₀

/-- Remove only one copy of each local predecessor. -/
def basic (s X Z : ℕ) : ℕ := s/s.gcd ((X-1)*(Z-1))

theorem raw_predecessors {s : ℕ}
    (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hx : X<Z)
    (hl : 10000*L 2≤L H) (hl' : 10000*L 2≤L J)
    (ht : (heightThreshold (1/10000) : ℝ) ≤ L H)
    (hx₁ : 999*L H < 334*L X) (hx₂ : 332*L X < 1000*L H)
    (hz₁ : 999*L J < 334*L Z) (hz₂ : 332*L Z < 1000*L J)
    (hs : 0<s) (hx' : s ∣ (X-1)*(X*H+1)) (hz' : s ∣ (Z-1)*(Z*J+1)) :
    35*L (basic s X Z) < 210*L (Z-X)+6*(L H+L J) ∧
      35*L (radical (basic s X Z)) < 35*L (Z-X)+L H+L J := by
  apply bases p q hx hl hl' ht hx₁ hx₂ hz₁ hz₂
  · apply dvd_mul_of_dvd_right
    exact strip hs (hx'.trans (Nat.mul_dvd_mul (dvd_mul_right ..) dvd_rfl))
  apply dvd_mul_of_dvd_right
  exact strip hs (hz'.trans (Nat.mul_dvd_mul (dvd_mul_left ..) dvd_rfl))

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 in
theorem base_index {i j d : ℕ}
    (p : Twisted H (a i) D A B c f) (q : Twisted J (a j) N G K u v)
    (hij : i<j)
    (hl : 10000*L 2≤L H) (hl' : 10000*L 2≤L J)
    (ht : (heightThreshold (1/10000) : ℝ) ≤ L H)
    (hx₁ : 999*L H < 334*L (a i)) (hx₂ : 332*L (a i) < 1000*L H)
    (hz₁ : 999*L J < 334*L (a j)) (hz₂ : 332*L (a j) < 1000*L J)
    (hi : a (i^2-1)=(a i-1)*(a i*H+1)) (hj : a (j^2-1)=(a j-1)*(a j*J+1))
    (hd : 0<d) (hdi : d ∣ i^2-1) (hdj : d ∣ j^2-1) :
    35*L (basic (a d) (a i) (a j)) < 210*L (a j-a i)+6*(L H+L J) ∧
      35*L (radical (basic (a d) (a i) (a j))) < 35*L (a j-a i)+L H+L J := by
  apply raw_predecessors p q (increasing hij) hl hl' ht hx₁ hx₂ hz₁ hz₂ (A211384ABC.pos d hd)
  · rw [←hi]
    exact term_dvd hdi
  rw [←hj]
  exact term_dvd hdj

end A211384ABC.Twisted
