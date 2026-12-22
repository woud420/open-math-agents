import A211384Track22FinitePowerReturnCycle

/-!
# Simultaneous losses in every prime direction

At the return index j, for each decomposition j = vz with
v prime we have Q(v,z) = R(z) Q(v,pz) and R(z)>1.
Every prime divisor of R(z) is absent at a different deletion.
-/

namespace A211384Rounding.PowerLoss

variable {p j u v w z y r d : ℕ}

theorem FirstReturn.split (h : FirstReturn p j) (hv : v.Prime)
    (he : v*z = j) :
    3 ≤ z ∧ z < j ∧ 1 < scaleRatio p z ∧
    Q v z = scaleRatio p z * Q v (p*z) := by
  have h₀ := h.large
  have hz : 0 < z := Nat.pos_of_mul_pos_left (by omega : 0 < v*z)
  have hl := lt_index hv.one_lt hz
  rw [he] at hl
  have hz₁ : z ≠ 1 := by
    intro hh
    rw [hh,Nat.mul_one] at he
    subst v
    have ha := prime_step (prime_iff.mpr hv) (by omega)
    have hb := h.rise
    have := positive (show 0 < j-1 by omega)
    omega
  have hz₂ : z ≠ 2 := by
    intro hh
    rw [hh] at he
    have ha := avoid_two hv
    rw [he] at ha
    exact h.rise.not_ge ha
  have hp := h.below
  have ha := scale_eq h.prime hz (by omega)
  have hb := scale_eq h.prime (show 0 < j by omega) hp
  rw [h.exact,Nat.one_mul] at hb
  refine ⟨by omega,hl,h.prior z (by omega) hl,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (positive (show 0 < p by omega))
  apply Nat.eq_of_mul_eq_mul_right (positive hz)
  calc
    Q v z * a p * a z = Q v z * a z * a p := Nat.mul_right_comm ..
    _ = a (j*p) := by rw [quot,he,hb,quot]
    _ = Q v (p*z) * (scaleRatio p z*a z*a p) := by
      rw [ha,quot,Nat.mul_comm z,quot,Nat.mul_left_comm v,he,Nat.mul_comm p]
    _ = scaleRatio p z * Q v (p*z) * a p * a z := by ring

theorem FirstReturn.partner (h : FirstReturn p j) (hv : v.Prime)
    (he : v*z = j) (hr : r.Prime) (hrz : r ∣ scaleRatio p z) :
    ∃ w y, w.Prime ∧ w*y = j ∧ v ≠ w ∧
      ¬r ∣ Q w y ∧ 2*Q w (p*y) ≤ Q w y := by
  obtain ⟨_,_,_,hh⟩ := h.split hv he
  have h₁ : r ∣ Q v z := by rw [hh];exact Nat.dvd_trans hrz (Nat.dvd_mul_right ..)
  have h₂ : r ∣ a j := by
    rw [← he,← quot]
    exact Nat.dvd_trans h₁ (Nat.dvd_mul_right ..)
  obtain ⟨w,y,hw,hy,_,_,hrw,_⟩ := h.avoid hr.one_lt h₂
  obtain ⟨_,_,hw₁,hw₂⟩ := h.split hw hy
  refine ⟨w,y,hw,hy,?_,hrw,by rw [hw₂];exact Nat.mul_le_mul_right _ hw₁⟩
  intro heq
  subst w
  have h₃ := Nat.eq_of_mul_eq_mul_left hv.pos (he.trans hy.symm)
  exact hrw (h₃ ▸ h₁)

theorem FirstReturn.two_losses (h : FirstReturn p j) :
    ∃ v z w y r, v.Prime ∧ w.Prime ∧ v*z = j ∧ w*y = j ∧ v ≠ w ∧
      r.Prime ∧ r ∣ scaleRatio p z ∧ ¬r ∣ Q w y ∧
      2*Q v (p*z) ≤ Q v z ∧ 2*Q w (p*y) ≤ Q w y := by
  have hj := h.large
  obtain ⟨v,hv,z,hz⟩ := Nat.exists_prime_and_dvd (by omega : j ≠ 1)
  obtain ⟨_,_,hv₁,hv₂⟩ := h.split hv hz.symm
  obtain ⟨r,hr,hrz⟩ := Nat.exists_prime_and_dvd hv₁.ne'
  obtain ⟨w,y,hw,hy,hvw,hry,hl⟩ := h.partner hv hz.symm hr hrz
  exact ⟨v,z,w,y,r,hv,hw,hz.symm,hy,hvw,hr,hrz,hry,
    by rw [hv₂];exact Nat.mul_le_mul_right _ hv₁,hl⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.FirstReturn.two_losses
