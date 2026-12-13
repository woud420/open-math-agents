import A211384BridgeFourthRemainder

/-!
# The nonzero small remainder for the fourth power

After cancellation kH has the scale n w³ + n w J, where
J=Dt−nw. Its expanded form is positive for n large compared
with w and D.
-/

namespace A211384Bridge.Fourth
set_option maxHeartbeats 2200000

variable {H u n D w t z J : ℕ}

theorem size_J (h₁ : w*u+t=(H+1)*D) (h₂ : t*u+w=(H+1)*n)
    (hu : 1<u) (hn : D<n) :
    ∃ J : ℕ, 0<J ∧ D*t=n*w+J ∧ J*H ≤ t^2 := by
  have h₀ : w<t := by
    have h₀ := Nat.mul_lt_mul_of_pos_left hn (show 0<H+1 by omega)
    rw [←h₁,←h₂] at h₀
    by_contra! he
    have h₄ := Nat.mul_le_mul_right (u-1) he
    rw [Nat.mul_sub,Nat.mul_sub] at h₄
    have h₅ := Nat.le_mul_of_pos_right w (show 0<u by omega)
    have h₆ := Nat.le_mul_of_pos_right t (show 0<u by omega)
    omega
  have h₃ : t^2+(H+1)*(n*w)=w^2+(H+1)*(D*t) := by
    linear_combination t*h₁ - w*h₂
  have h₄ := Nat.pow_lt_pow_left h₀ (by decide : 2≠0)
  have h₅ := Nat.lt_of_mul_lt_mul_left (show (H+1)*(n*w)<(H+1)*(D*t) by omega)
  let J := D*t-n*w
  have h₆ : D*t=n*w+J := (Nat.add_sub_of_le h₅.le).symm
  refine ⟨J,Nat.sub_pos_of_lt h₅,h₆,?_⟩
  rw [h₆,mul_add (H+1)] at h₃
  linarith only [h₃,Nat.zero_le (w^2),Nat.zero_le J]

theorem carry (h : (t:ℤ)^2-w^2=(D*t-n*w:ℤ)*(H+1))
    (hz : z*H=(n-w)^2+D*t) (hw : 0<w) (hn : 4*w≤n) (hd : 4*D^2≤n)
    (hJ : D*t=n*w+J) :
    ∃ k : ℕ, 0<k ∧ k+z*w^2=D^2*J ∧
      k*H ≤ J^2+2*n*w*J+n*w^3 := by
  have he' : D^2*J*H+(D^2*(w^2+J)+w^4+J*w^2)=
      z*w^2*H+(J^2+2*n*w*J+n*w^3) := by
    zify at hJ ⊢
    have hz' : (z:ℤ)*H=(n-w:ℤ)^2+D*t := by
      zify [show w≤n by omega] at hz
      exact hz
    rw [hJ] at h hz'
    have ha : (D:ℤ)^2*t^2=(n*w+J:ℤ)^2 := by rw [←mul_pow,hJ]
    linear_combination -D^2*h - w^2*hz' + ha
  have h₀ : D^2*(w^2+J)+w^4+J*w^2 < J^2+2*n*w*J+n*w^3 := by
    have ha := Nat.mul_le_mul_right (w^2+J) hd
    have hb := Nat.mul_le_mul_right (w^3) hn
    have hc := Nat.mul_le_mul_right (w*J) hn
    have hd := Nat.mul_le_mul_left (n*J) (show 1≤w by omega)
    have he := Nat.mul_le_mul_left (n*w^2) (show 1≤w by omega)
    linarith only [ha,hb,hc,hd,he,Nat.zero_le (J^2),
      Nat.mul_pos (show 0<n by omega) (pow_pos hw 3),Nat.zero_le (n*w*J)]
  have h₁ : z*w^2<D^2*J := Nat.lt_of_mul_lt_mul_right
    (show z*w^2*H<D^2*J*H by omega)
  let k:=D^2*J-z*w^2
  have h₂ : k+z*w^2=D^2*J := Nat.sub_add_cancel h₁.le
  refine ⟨k,Nat.sub_pos_of_lt h₁,h₂,?_⟩
  rw [←h₂,add_mul] at he'
  omega

end A211384Bridge.Fourth
