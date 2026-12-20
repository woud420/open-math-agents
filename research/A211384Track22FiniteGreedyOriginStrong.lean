import A211384Track22FiniteGreedyOriginScreen

/-!
# Every prime discarded above a surviving step must support the same factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_joint_cut (hp : 1<p) (hq : 0<q) (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hv : w∣d) (hc : c∣originJoint p q z d i j) :
    c∣residual (a (p*i)) (w*a z) := by
  have hz := Nat.zero_lt_of_lt hi.2.1
  have h₀ := positive (Nat.mul_pos (by omega : 0<p) hi.1)
  have h₁ := positive (Nat.mul_pos hq hj.1)
  have h₂ := Nat.mul_pos hq hz
  apply Nat.dvd_trans (Nat.dvd_trans hc (Nat.gcd_dvd_left ..))
  rw [cornerRaw,←residual_cancel (Nat.mul_pos h₀ h₁),←residual_scale h₀ (positive h₂)]
  apply corner_restrict (Nat.mul_pos h₀ h₁) (Nat.mul_pos h₀ (positive h₂))
    (Nat.mul_dvd_mul_left _ (divides (Nat.mul_dvd_mul_left _ hj.2.2)))
  rw [Nat.mul_assoc w,Nat.mul_comm (_*_) d,Nat.mul_assoc p q]
  exact Nat.mul_dvd_mul hv (Nat.mul_dvd_mul_left _ (in_modulus hp h₂))

def OriginStrong (p z u v c i : Nat) :=
  ∀ r∈(z/i).primeFactors, r^u<spanRisePart p z r ∧ z<spanRisePart p z r^v ∧
    c∣residual (spanRisePart p z r) (originBudget p z u v)

theorem origin_strong (hp : 0<p) (hi : CornerIndex z i) (hc : 1<c)
    (hd : c∣residual (a (p*i)) (originBudget p z u v*a z)) :
    OriginStrong p z u v c i := by
  intro r hr
  have h₀ := (Nat.mem_primeFactors.mp hr).1
  have h₁ := (Nat.mem_primeFactors.mp hr).2.1
  have hz := Nat.zero_lt_of_lt hi.2.1
  have hrz : r∈z.primeFactors := Nat.mem_primeFactors.mpr
    ⟨h₀,Nat.dvd_trans h₁ hi.complement.2.1,hz.ne'⟩
  have hi' : i∣z/r := by
    apply (Nat.dvd_div_iff_mul_dvd (Nat.mem_primeFactors.mp hrz).2.1).mpr
    exact Nat.dvd_trans (Nat.mul_dvd_mul_right h₁ _) (by rw [hi.complement.2.2])
  have hx := positive (Nat.mul_pos hp (tie_mass_div hrz).1)
  have hh : c∣residual (spanRisePart p z r) (originBudget p z u v) := by
    rw [spanRisePart,←residual_cancel hx,Nat.mul_comm (a z)]
    exact Nat.dvd_trans hd (corner_strip_pair hx (positive (Nat.mul_pos hp hi.1))
      (divides (Nat.mul_dvd_mul_left _ hi')))
  have he : r∉originScreen p z u v := by
    intro he
    have ht := (residual_spec (Nat.pos_of_dvd_of_pos (residual_dvd ..) hx)).mpr
      (show spanRisePart p z r∣1*originBudget p z u v by
        rw [Nat.one_mul];exact Finset.dvd_prod_of_mem _ he)
    exact Nat.not_lt_of_ge (Nat.le_of_dvd (by decide : 0<1) (Nat.dvd_trans hh ht)) hc
  exact ⟨Nat.lt_of_not_ge (fun h=>he (Finset.mem_filter.mpr ⟨hrz,Or.inl h⟩)),
    Nat.lt_of_not_ge (fun h=>he (Finset.mem_filter.mpr ⟨hrz,Or.inr h⟩)),hh⟩

end A211384Rounding
#print axioms A211384Rounding.origin_joint_cut
#print axioms A211384Rounding.origin_strong
