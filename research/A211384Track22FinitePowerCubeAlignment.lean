import A211384Track22FinitePowerCubeThreshold

/-!
# Equality in the cube comparison

For t=S we have bD+1=XS, hence b and S are coprime.
Cancellation forces u=S. Also b divides C−1.
-/

namespace A211384Rounding.PowerLoss

variable {X C S Z u g D t b p v : ℕ}

theorem cube_match (hu : 0 < u) (hv : u ≤ S)
    (hz : 0 < Z) (hd : Z ∣ u*(C-1)) (he : b*Z+S = C*S)
    (ht : b*D+1 = X*S) :
    u = S ∧ b ∣ C-1 ∧ b ∣ X*S-1 ∧ S ∣ Z := by
  have hc : b.Coprime S := by
    have h : (b*D).Coprime (X*S) := by rw [←ht,Nat.coprime_self_add_right];simp
    exact h.of_dvd (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..)
  have ha : (C-1)*S = b*Z := by rw [Nat.sub_mul,Nat.one_mul,←he];omega
  have hb : b ∣ C-1 := hc.dvd_of_dvd_mul_right (by rw [ha];exact Nat.dvd_mul_right ..)
  have hz' : S ∣ Z := hc.symm.dvd_of_dvd_mul_left (by rw [←ha];exact Nat.dvd_mul_left ..)
  obtain ⟨v,hv'⟩ := hd
  have hw : u*b = v*S := by
    apply Nat.eq_of_mul_eq_mul_left hz
    calc
      _ = u*(b*Z) := by ring
      _ = Z*v*S := by rw [←ha,← Nat.mul_assoc u,hv']
      _ = _ := by ring
  have ht₁ : S ∣ u := hc.symm.dvd_of_dvd_mul_right (by rw [hw];exact Nat.dvd_mul_left ..)
  exact ⟨Nat.le_antisymm hv (Nat.le_of_dvd hu ht₁),hb,
    by rw [← ht,Nat.add_sub_cancel];exact Nat.dvd_mul_right ..,hz'⟩

theorem matched_power {m k : ℕ} (hu : 0 < u) (hv : u ≤ X^k)
    (hz : 0 < Z) (hd : Z ∣ u*(X^m-1)) (he : b*Z+X^k = X^m*X^k)
    (ht : b*D+1 = X*X^k) :
    u = X^k ∧ b ∣ X^(m.gcd (k+1))-1 ∧ X^k ∣ Z := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cube_match hu hv hz hd he ht
  rw [←pow_succ'] at h₃
  have h := Nat.dvd_gcd h₂ h₃
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at h
  exact ⟨h₁,h,h₄⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.matched_power
