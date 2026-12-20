import A211384Track22FiniteReturnCommonLeft

/-!
# The opposite intervals must overlap along both crossed pairings
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem ReturnCommon.slice (htt : ReturnCommon p q z b r s u v)
    (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hy : a (z-1)<6*b) :
    a (z-1)*(a (z/r)*a (z/v))<6*(a (p*(z/r))*a (q*(z/v))) ∧
      z/r<q*(z/v) ∧ z/v<p*(z/r) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have h₁ := htt.side hp hq
  have h₂ := htt.exch.symm.side hq hp
  rw [joint_cell_swap] at h₂
  obtain ⟨hr,_,_,hv,hr',_,_,hv',_,_,hd⟩ := htt
  have h₃ := h.return_six_cut hz hc hs hf hr
  have h₄ := h.return_six_cut hz hc hs hf hv
  have hj := Nat.dvd_trans hd (Nat.lcm_dvd (Nat.dvd_mul_right_of_dvd h₁ _)
    (Nat.dvd_mul_left_of_dvd h₂ _))
  have h₅ := Nat.le_of_dvd (Nat.mul_pos (q_pos (by omega : 0<p) (tie_mass_div hr).1)
    (q_pos (by omega : 0<q) (tie_mass_div hv).1)) hj
  have h₆ := lt_of_lt_of_le hy (Nat.mul_le_mul_left 6 h₅)
  have h₇ := Nat.mul_lt_mul_of_pos_right h₆
    (Nat.mul_pos (positive (tie_mass_div hr).1) (positive (tie_mass_div hv).1))
  rw [Nat.mul_assoc 6,Nat.mul_mul_mul_comm (Q p ..),quot,quot] at h₇
  refine ⟨h₇,?_,?_⟩
  · by_contra! hh
    have h₈ := Nat.mul_lt_mul_of_pos_right hr' (tie_mass_div hr).1
    rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr).2.1] at h₈
    apply Nat.not_lt_of_ge _ h₇
    exact le_trans (Nat.mul_le_mul h₄ (Nat.mul_le_mul (term_mono (by omega : p*(z/r)≤z-1))
      (term_mono hh))) (le_of_eq (by ac_rfl))
  · by_contra! hh
    have h₈ := Nat.mul_lt_mul_of_pos_right hv' (tie_mass_div hv).1
    rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hv).2.1] at h₈
    apply Nat.not_lt_of_ge _ h₇
    exact le_trans (Nat.mul_le_mul h₃ (Nat.mul_le_mul (term_mono hh)
      (term_mono (by omega : q*(z/v)≤z-1)))) (le_of_eq (by ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.ReturnCommon.slice
