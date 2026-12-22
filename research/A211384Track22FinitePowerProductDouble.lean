import A211384Track22FinitePowerProductLoss

/-!
# An absolute discrepancy test

Do not assume the rise D is smaller than J. For a unit step,
e=qJ−bD−1 has U | ve and V | we, with either sign allowed.
If q>w, coprimality excludes the zero discrepancy.
-/

namespace A211384Rounding.PowerLoss

variable {U V J D q w v b : ℕ}

theorem TwoSteps.not_balanced (t : TwoSteps U V J D q w v b)
    (hw : w < q) : q*J ≠ b*D+1 := by
  have h₁ := t.upper
  have h₂ := t.lower
  have hv := t.nonzero
  have hu := t.pos
  have hw' : 0 < w := Nat.pos_of_mul_pos_right (by
    rw [h₂];exact Nat.mul_pos hv (by have := t.order;omega) : 0 < w*U)
  intro he
  rw [Nat.mul_add,Nat.mul_add] at h₁
  have h₃ : q*U=b*V := by omega
  have h₄ : q*v=b*w := by
    apply Nat.eq_of_mul_eq_mul_right hu
    rw [Nat.mul_right_comm,h₃,Nat.mul_assoc b w,h₂]
    ring
  have h₅ : q.Coprime b := by
    have h₆ : (q*J).Coprime (b*D) := by
      rw [he]
      exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    exact (h₆.of_dvd_left (Nat.dvd_mul_right ..)).of_dvd_right (Nat.dvd_mul_right ..)
  have h₇ := h₅.dvd_of_dvd_mul_left (show q ∣ b*w by rw [←h₄];exact Nat.dvd_mul_right ..)
  exact hw.not_ge (Nat.le_of_dvd hw' h₇)

theorem TwoSteps.absent (t : TwoSteps U V J D q w v b)
    (hw : w < q) :
    (b*D+1 < q*J ∧ U ≤ v*(q*J-(b*D+1)) ∧ V ≤ w*(q*J-(b*D+1))) ∨
    (q*J < b*D+1 ∧ U ≤ v*(b*D+1-q*J) ∧ V ≤ w*(b*D+1-q*J)) := by
  have h := t.upper
  rw [Nat.mul_add,Nat.mul_add] at h
  have h₁ := t.lower
  have hu := t.pos
  have hv := t.nonzero
  have hw' : 0 < w := Nat.pos_of_mul_pos_right (by
    rw [h₁];exact Nat.mul_pos hv (by have := t.order;omega) : 0 < w*U)
  have h₂ : U ∣ v*(b*V) := by
    rw [Nat.mul_left_comm,←h₁]
    exact dvd_mul_of_dvd_right (Nat.dvd_mul_left ..) _
  have h₃ : V ∣ w*(q*U) := by
    rw [Nat.mul_left_comm,h₁]
    exact dvd_mul_of_dvd_right (Nat.dvd_mul_left ..) _
  have h₄ := dvd_mul_of_dvd_right (Nat.dvd_mul_left U q) v
  have h₅ := dvd_mul_of_dvd_right (Nat.dvd_mul_left V b) w
  rcases lt_or_gt_of_ne (t.not_balanced hw) with hg|hg
  · right
    refine ⟨hg,Nat.le_of_dvd (Nat.mul_pos hv (by omega)) ?_,
      Nat.le_of_dvd (Nat.mul_pos hw' (by omega)) ?_⟩
    · rw [show b*D+1-q*J=q*U-b*V by omega,Nat.mul_sub]
      exact Nat.dvd_sub h₄ h₂
    · rw [show b*D+1-q*J=q*U-b*V by omega,Nat.mul_sub]
      exact Nat.dvd_sub h₃ h₅
  · left
    refine ⟨hg,Nat.le_of_dvd (Nat.mul_pos hv (by omega)) ?_,
      Nat.le_of_dvd (Nat.mul_pos hw' (by omega)) ?_⟩
    · rw [show q*J-(b*D+1)=b*V-q*U by omega,Nat.mul_sub]
      exact Nat.dvd_sub h₂ h₄
    · rw [show q*J-(b*D+1)=b*V-q*U by omega,Nat.mul_sub]
      exact Nat.dvd_sub h₅ h₃

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.TwoSteps.absent
