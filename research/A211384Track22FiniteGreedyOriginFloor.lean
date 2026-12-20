import A211384Track22FiniteGreedyOriginRow

/-!
# The retained denominator is exactly an lcm of prime deletion charges
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_floor_le (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hl : ∀ i∈l,CornerIndex z i) :
    originFloor p q z d l∣residual (requirement p q z) d := by
  apply Finset.lcm_dvd
  intro i hi
  have hv := hl _ hi
  apply corner_strip_pair (requirement_pos hp hq hz) (origin_foot_pos hp hq hz hv.1)
  unfold originFoot
  split
  · exact corner_raw_need hp hq hz hv hv
  exact corner_restrict (Nat.mul_pos (positive (Nat.mul_pos hp hv.1))
    (positive (Nat.mul_pos hq hz))) (Nat.mul_pos (positive (Nat.mul_pos hp hz))
    (positive (Nat.mul_pos hq hz)))
    (Nat.mul_dvd_mul_right (divides (Nat.mul_dvd_mul_left _ hv.2.2)) _) (Nat.dvd_refl _)

theorem origin_row_power (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (ht : IsPrime t)
    (hd : t^n∣cornerRaw p q z i j) :
    ∃ v∈primeRows z, t^n∣originFoot p q z v := by
  obtain ⟨x,y,hx,hy,hu⟩ := prime_cut_raw hp hq hi hj
  have h₁ := Nat.dvd_trans hd hu
  have h₂ := positive (Nat.mul_pos hp hx.1.1)
  have h₃ := positive (Nat.mul_pos hq hy.1.1)
  by_cases he : p=q
  · subst q
    have hc := Nat.mul_pos h₂ h₃
    have hg : cornerRaw p p z x y∣Nat.lcm (originFoot p p z x) (originFoot p p z y) := by
      apply (residual_spec hc).mpr
      have h₄ := (residual_spec (Nat.mul_pos h₂ h₂)).mp (show
        cornerRaw p p z x x∣Nat.lcm (originFoot p p z x) (originFoot p p z y) by
          simp only [originFoot];exact Nat.dvd_lcm_left ..)
      have h₅ := (residual_spec (Nat.mul_pos h₃ h₃)).mp (show
        cornerRaw p p z y y∣Nat.lcm (originFoot p p z x) (originFoot p p z y) by
          simp only [originFoot];exact Nat.dvd_lcm_right ..)
      apply (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
      rw [Nat.mul_pow,Nat.pow_two (a (p*x)),Nat.pow_two (a (p*y)),Nat.pow_two]
      exact Nat.mul_dvd_mul h₄ h₅
    rcases rise_two_powers (origin_foot_pos hp hp hz hx.1.1) (origin_foot_pos hp hp hz hy.1.1)
      ht (Nat.dvd_trans h₁ hg) with he|he
    · exact ⟨x,(prime_rows_iff hz).mpr hx,he⟩
    exact ⟨y,(prime_rows_iff hz).mpr hy,he⟩
  refine ⟨x,(prime_rows_iff hz).mpr hx,?_⟩
  rw [originFoot,if_neg he]
  exact Nat.dvd_trans h₁ (corner_restrict (Nat.mul_pos h₂ h₃) (Nat.mul_pos h₂
    (positive (Nat.mul_pos hq hz))) (Nat.mul_dvd_mul_left _
      (divides (Nat.mul_dvd_mul_left _ hy.1.2.2))) (Nat.dvd_refl _))

end A211384Rounding
#print axioms A211384Rounding.origin_floor_le
#print axioms A211384Rounding.origin_row_power
