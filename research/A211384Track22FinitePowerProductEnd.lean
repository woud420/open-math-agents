import A211384Track22FinitePowerProductDescent

/-!
# A second unit step at p²+p+1

Write a(p²)=XB, a(p²+p)=XZ. In the square root interval,
if the jump at p²+p+1 is one then b=X−1 since b+1 is
a positive multiple of X below 2X. For d=b−v,
dZ=hB+J−1 and (X−1)(Z−B)=(h+1)B−1. If d<h these
equations imply (X−1)B < (h−1)(h+1)B.
-/

namespace A211384Rounding.PowerLoss

variable {X B Z J b v h : ℕ}

theorem cube_single_price (hx : 7 ≤ X) (hh : h^2 ≤ X)
    (hz : B < Z) (hj : 2 ≤ J) (hl : J ≤ B)
    (hu : (X+h)*(X*B)=b*(X*Z+1)+1)
    (hv : v*Z+J=X*B) :
    b+1=X ∧ v+h=b ∧ h*(Z-B)+1 = J ∧
    (X-1)*(Z-B)+1=(h+1)*B := by
  have hh' : h+1<X := by nlinarith
  have hb : b < X+h := by
    by_contra! h₁
    have := Nat.mul_le_mul h₁ (show X*B ≤ X*Z+1 by
      have := Nat.mul_le_mul_left X hz.le;omega)
    omega
  have hd : X ∣ b+1 := by
    rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc] at hu
    apply (Nat.dvd_add_iff_right (show X ∣ b*(X*Z) from
      dvd_mul_of_dvd_right (Nat.dvd_mul_right ..) _)).mpr
    rw [←hu];exact dvd_mul_of_dvd_right (Nat.dvd_mul_right ..) _
  obtain ⟨l,hl'⟩ := hd
  have hl₁ : l < 2 := Nat.lt_of_mul_lt_mul_left (by omega : X*l < X*2)
  rcases (show l=0 ∨ l=1 by omega) with h₁|h₁
  · rw [h₁,Nat.mul_zero] at hl';omega
  rw [h₁,Nat.mul_one] at hl'
  have he : (X+h)*B=b*Z+1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < X by omega)
    rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm X b]
    rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc,hl'] at hu
    exact hu
  have hr : b*(Z-B)+1=(h+1)*B := by
    rw [Nat.add_mul,← hl',Nat.add_mul b,Nat.one_mul] at he
    rw [Nat.mul_sub,Nat.add_mul,Nat.one_mul]
    have := Nat.mul_le_mul_left b hz.le
    omega
  have hi : b*Z+1=v*Z+h*B+J := by
    rw [←he,Nat.add_mul]
    omega
  have hle : b ≤ v+h := by
    by_contra! hg
    have := Nat.mul_le_mul_right Z hg
    rw [Nat.succ_mul,Nat.add_mul] at this
    have := Nat.mul_le_mul_left h hz.le
    omega
  have hg : v+h ≤ b := by
    by_contra! hg
    have hl₂ : b ≤ v+(h-1) := by omega
    have h₂ := Nat.mul_le_mul_right Z hl₂
    rw [Nat.add_mul] at h₂
    have h₀ : 0<h := by
      by_contra! H
      rw [show h=0 by omega,Nat.zero_mul] at hi
      rw [show h=0 by omega,Nat.zero_sub,Nat.zero_mul] at h₂
      omega
    have h₃ : B < (h-1)*(Z-B) := by
      rw [Nat.mul_sub,Nat.sub_mul h 1 B,Nat.one_mul]
      have := Nat.le_mul_of_pos_left Z h₀
      have := Nat.le_mul_of_pos_left B h₀
      omega
    have h₄ := Nat.mul_lt_mul_of_pos_left h₃ (show 0<b by omega)
    rw [Nat.mul_left_comm] at h₄
    have h₅ := Nat.mul_le_mul_left (h-1) (show b*(Z-B) ≤ (h+1)*B by omega)
    have h₆ := Nat.mul_le_mul_right B (show (h-1)*(h+1) ≤ b by
      rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,←sq];omega)
    rw [Nat.mul_assoc] at h₆
    omega
  have h₁ := Nat.le_antisymm hg hle
  rw [← h₁,Nat.add_mul] at hi
  have := Nat.mul_le_mul_left h hz.le
  exact ⟨hl',h₁,by rw [Nat.mul_sub];omega,by rwa [show X-1=b by omega]⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_single_price
