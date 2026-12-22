import A211384Track22FinitePowerProductBounds

/-!
# Bounds for the two earlier multipliers

Put T=Z−B and let β satisfy (h+1)J=β(X−1)+1.
Then T=β+(h+1)L and J=hβ+1+h(h+1)L,
where B=J+(X−1)L. Both B and L are multiples of u.
-/

namespace A211384Rounding.PowerLoss

variable {p h X B T J u β : ℕ}

theorem price_factor (hx : 7 ≤ X) (hs : h+1 < X) (h₀ : J ≤ B)
    (hj : J ≤ X) (ht : h*T+1 = J)
    (hb : (X-1)*T+1=(h+1)*B)
    (he : (h+1)*J+β=β*X+1)
    (hd : u ∣ B) (hu : (X-1)*u ∣ X*B-J) :
    u ∣ h*β+1 ∧ h*(h+1)*B < X*X ∧
    ∃ L, B=J+(X-1)*L ∧ T=β+(h+1)*L ∧ u ∣ L := by
  have h₁ : X*B-J=(X-1)*B+(B-J) := by
    rw [Nat.sub_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_left B (by omega : 0<X)
    omega
  rw [h₁] at hu
  have hv := (Nat.dvd_add_iff_right (Nat.mul_dvd_mul_left (X-1) hd)).mpr hu
  obtain ⟨k,hk⟩ := hv
  rw [Nat.mul_assoc] at hk
  let L := u*k
  have he' : B=J+(X-1)*L := by unfold L;omega
  have ht' : T = β+(h+1)*L := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<X-1 by omega)
    rw [Nat.mul_add,Nat.mul_left_comm (X-1) (h+1),Nat.sub_mul X 1 β,Nat.one_mul,Nat.mul_comm X β]
    rw [he',Nat.mul_add] at hb
    have := Nat.le_mul_of_pos_right β (show 0<X by omega)
    omega
  refine ⟨?_,?_,L,he',ht',Nat.dvd_mul_right ..⟩
  · have hl := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (Nat.dvd_mul_right u k) (X-1))).mpr
      (show u ∣ J+(X-1)*L by rwa [←he'])
    rw [←ht,ht',Nat.mul_add,Nat.add_right_comm] at hl
    exact (Nat.dvd_add_iff_left
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.dvd_mul_right u k) (h+1)) h)).mpr hl
  · have h₂ := congrArg (h*·) hb
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm h (X-1),←Nat.mul_assoc h (h+1)] at h₂
    have h₃ := Nat.mul_le_mul_left (X-1) (show h*T ≤ X-1 by omega)
    rw [Nat.sub_mul X 1 (X-1),Nat.one_mul,Nat.mul_sub X X 1,Nat.mul_one] at h₃
    have := Nat.le_mul_of_pos_left X (by omega : 0<X)
    omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.price_factor
