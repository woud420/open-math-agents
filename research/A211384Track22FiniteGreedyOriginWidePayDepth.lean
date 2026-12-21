import A211384Track22FiniteGreedyOriginWidePayPair

/-!
# The compensation can be forced above the base using only the quotient support
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_pay_tall (hx : 0<x) (hy : 0<y) (hz : 1<z)
    (hl : Nat.lcm x y<2^k*z)
    (hc : 0<c) (hv : 0<v) (ht : 0<t)
    (hd : residual (a (Nat.lcm x y)) (t*Nat.lcm (a x) (a y))∣c)
    (hh : (a (z-1)*v^k)^c.primeFactors.card*t*Nat.lcm (a x) (a y)<a (Nat.lcm x y)) :
    ∃ d,z≤d ∧ d∣Nat.lcm x y ∧ ¬d∣x ∧ ¬d∣y ∧ v<multiplier d := by
  have h₁ := Nat.lcm_pos hx hy
  have h₂ := Nat.lcm_pos (positive hx) (positive hy)
  have h₃ := Nat.mul_pos ht h₂
  rw [Nat.mul_assoc _ t] at hh
  obtain ⟨s,hs,he⟩ := origin_tall_large h₃ hc (positive h₁) hh hd
    (Nat.mul_pos (positive (by omega : 0<z-1)) (Nat.pow_pos hv)) le_rfl
  have hs' := (Nat.mem_primeFactors.mp hs).1
  have hu := positive (by omega : 0<z-1)
  obtain ⟨j,hj,hY,h₄⟩ := origin_tall_threshold hs' hu
  obtain ⟨w,hw,hv',h₅⟩ := origin_tall_threshold hs' hv
  have h₆ := Nat.mul_le_mul h₄ (Nat.pow_le_pow_left h₅ k)
  rw [←Nat.pow_mul,←Nat.pow_add] at h₆
  have h₇ : j-1+(w-1)*k<(a (Nat.lcm x y)).factorization s-
      (t*Nat.lcm (a x) (a y)).factorization s := by
    by_contra! h
    exact Nat.not_le_of_gt he (le_trans (Nat.pow_le_pow_right hs'.pos h) h₆)
  have h₈ : (t*Nat.lcm (a x) (a y)).factorization s+(j-1)+k*(w-1)<
      (a (Nat.lcm x y)).factorization s := by rw [Nat.mul_comm k];omega
  have h₉ : ∀ d,0<d → d∣Nat.lcm x y →
      (a d).factorization s>(t*Nat.lcm (a x) (a y)).factorization s+(j-1) → z≤d := by
    intro d hd _ h
    by_contra! h'
    have h₆ := Nat.le_of_dvd (positive hd) ((hs'.pow_dvd_iff_le_factorization
      (positive hd).ne').mpr (show j≤(a d).factorization s by omega))
    exact Nat.not_lt_of_ge (le_trans h₆ (term_mono (by omega))) hY
  obtain ⟨d,hd,hv'',hf,hl⟩ := origin_tall_parent h₁ hs' hl h₉ h₈
  rw [Nat.sub_add_cancel hw] at hl
  have h₁₀ := positive (show 0<d by omega)
  refine ⟨d,hv'',hd,?_,?_,lt_of_lt_of_le hv' (Nat.le_of_dvd (mul_pos_of_step (by omega)) hl)⟩
  · intro hd'
    exact Nat.not_le_of_gt hf (le_trans (joint_value_dvd h₁₀ h₃ (Nat.dvd_mul_left_of_dvd
      (Nat.dvd_trans (divides hd') (Nat.dvd_lcm_left ..)) _) s) (Nat.le_add_right ..))
  intro hd'
  exact Nat.not_le_of_gt hf (le_trans (joint_value_dvd h₁₀ h₃ (Nat.dvd_mul_left_of_dvd
    (Nat.dvd_trans (divides hd') (Nat.dvd_lcm_right ..)) _) s) (Nat.le_add_right ..))

end A211384Rounding
#print axioms A211384Rounding.origin_pay_tall
