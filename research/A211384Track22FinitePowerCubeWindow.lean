import A211384Track22FinitePowerCubeBalance

/-!
# Eliminate the common factor C at the two earlier indices

If Z divides u(C−1) and bZ+t=CS, then Z divides
u(S−t) and u(t−S). Comparing with XZ>gC controls
the sign and the size. Equality t=S is incompatible with
D ≤ g whenever g divides X and is greater than one.
-/

namespace A211384Rounding.PowerLoss

variable {X C S Z u g D t b p v : ℕ}

theorem cube_remainders (hc : 1 ≤ C) (hd : Z ∣ u*(C-1))
    (he : b*Z+t = C*S) :
    Z ∣ u*(S-t) ∧ Z ∣ u*(t-S) := by
  have h₁ := dvd_mul_of_dvd_left hd S
  rw [Nat.mul_assoc,Nat.sub_mul,Nat.one_mul] at h₁
  have h₂ : Z ∣ u*(C*S-t) := by
    rw [← he,Nat.add_sub_cancel]
    exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)
  have h₃ := Nat.dvd_sub h₂ h₁
  have h₄ := Nat.dvd_sub h₁ h₂
  have h₅ := Nat.mul_le_mul_right S hc
  rw [Nat.one_mul] at h₅
  rw [← Nat.mul_sub, show C*S-t-(C*S-S) = S-t by omega] at h₃
  rw [← Nat.mul_sub, show C*S-S-(C*S-t) = t-S by omega] at h₄
  exact ⟨h₃,h₄⟩

theorem cube_ratio (hb : 0 < b) (hz : g*C < X*Z)
    (he : b*Z+t = C*S) :
    b*g < X*S := by
  apply Nat.lt_of_mul_lt_mul_right (a:=C)
  rw [Nat.mul_assoc b,Nat.mul_assoc X,Nat.mul_comm S C,← he]
  exact (Nat.mul_lt_mul_of_pos_left hz hb).trans_le
    (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ (by omega))

theorem cube_below (hx : 1 < X) (hg : 1 < g) (hdiv : g ∣ X)
    (hb : 0 < b) (hz : g*C < X*Z)
    (he : b*Z+t = C*S) (ht : b*D+1 = X*t) (hl : D ≤ g) :
    t < S := by
  have h₁ := cube_ratio hb hz he
  have h₂ := Nat.mul_le_mul_left b hl
  have h₃ := Nat.le_of_mul_le_mul_left
    (show X*t ≤ X*S by omega) (by omega : 0 < X)
  refine h₃.lt_of_ne ?_
  intro h
  subst t
  have h₄ : b*D=b*g := by omega
  rw [Nat.eq_of_mul_eq_mul_left hb h₄] at ht
  have hd := Nat.dvd_trans hdiv (Nat.dvd_mul_right X S)
  rw [← ht] at hd
  have := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right (Nat.dvd_mul_left ..)).mpr hd)
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_below
