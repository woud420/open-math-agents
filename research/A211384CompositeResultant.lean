import A211384CompositeProduct

/-!
# A small resultant at a prime cube

The variables satisfy gw=1+tY, H=Y+g+w+t, H∣Y(Y+1+g). First reduce
the last divisibility modulo H to obtain
  (w−1)(w+t)+1 = g + ℓH.
Eliminate g to obtain
  (ℓ(w+t)+t)H = (w+t−1)(w²+tw+1).
Multiplying the latter by ℓ³ and reducing modulo ℓ(w+t)+t gives
the nonzero resultant (ℓ+t)(t²+t²ℓ+ℓ²). It is too small if
Y≥T²⁰ and g,w≤T¹¹, once T≥53.
-/

namespace A211384Composite
set_option maxHeartbeats 1600000

variable {T Y g w t H ℓ : ℕ}

private theorem small_quotient (hT : 53≤T) (hy : T^20 ≤ Y)
    (hg : g≤T^11) (hw : w≤T^11) (ht : 0<t) (he : g*w=1+t*Y) :
    T^9 ≤ w ∧ t ≤ T^2 := by
  have hT₀ : 0<T := by omega
  have hy₀ : 0<Y := (pow_pos hT₀ 20).trans_le hy
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (pow_pos hT₀ 11)
    rw [←pow_add]
    exact hy.trans ((Nat.le_mul_of_pos_left Y ht).trans ((show t*Y≤g*w by omega).trans
      (Nat.mul_le_mul_right _ hg)))
  apply Nat.le_of_mul_le_mul_right _ hy₀
  exact (show t*Y ≤ g*w by omega).trans ((Nat.mul_le_mul hg hw).trans
    (by rw [←pow_add,show 11+11=2+20 by decide,pow_add]
        exact Nat.mul_le_mul_left _ hy))

theorem quotient_dvd (hH : H=Y+g+w+t) (he : g*w=1+t*Y)
    (hd : H∣Y*(Y+1+g)) :
    w^2+t*w+1 ≡ g+w+t [MOD H] := by
  rw [←ZMod.natCast_eq_natCast_iff]
  have h₀ : Y*(Y+1+g)+(g+w+t)+H*w=w^2+t*w+1+H*(Y+1) := by
    rw [hH]
    nlinarith only [he]
  have h₁ := congrArg (Nat.cast (R:=ZMod H)) h₀
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul H,Nat.cast_add (w^2+t*w+1),
    Nat.cast_mul H,ZMod.natCast_self,zero_mul,zero_mul,add_zero,add_zero,
    (ZMod.natCast_eq_zero_iff ..).mpr hd,zero_add] at h₁
  exact h₁.symm

theorem eliminate (hH : H=Y+g+w+t) (he : g*w=1+t*Y)
    (hℓ : w^2+t*w+1=g+w+t+ℓ*H) :
    (ℓ*(w+t)+t)*H+(w^2+t*w+1)=(w+t)*(w^2+t*w+1) := by
  have h₁ : (g+t)*(w+t)=t*H+1 := by rw [hH]; nlinarith only [he]
  rw [hℓ]
  nlinarith only [h₁,hℓ]

theorem resultant (h : (ℓ*(w+t)+t)*H+(w^2+t*w+1)=(w+t)*(w^2+t*w+1)) :
    ℓ*(w+t)+t ∣ (ℓ+t)*(t^2+t^2*ℓ+ℓ^2) := by
  let d := ℓ*(w+t)+t
  let z := w^2+t*w+1
  have h₁ : ℓ^2*z + d*(t*ℓ+t) = t^2+t^2*ℓ+ℓ^2 + d*(ℓ*(w+t)) := by
    unfold z d
    ring
  have h₂ : d ∣ (ℓ+t)*z := by
    have h₂ : (ℓ+t)*z+ℓ*d*H=d*z := by
      unfold z d
      nlinarith only [congrArg (ℓ*·) h]
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_left d ℓ) H)).mp
    rw [h₂]
    exact dvd_mul_right ..
  have h₃ := congrArg ((ℓ+t)*·) h₁
  rw [mul_add (ℓ+t) (ℓ^2*z),mul_add (ℓ+t) (t^2+t^2*ℓ+ℓ^2),mul_left_comm (ℓ+t) (ℓ^2)] at h₃
  apply (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_right d (ℓ*(w+t))) (ℓ+t))).mp
  rw [← h₃]
  exact dvd_add (dvd_mul_of_dvd_right h₂ _)
    (dvd_mul_of_dvd_right (dvd_mul_right ..) _)

theorem resultant_bound (hT : 53≤T) (hy : T^20 ≤ Y)
    (hg : g≤T^11) (hw : w≤T^11) (ht : 0<t) (he : g*w=1+t*Y)
    (hH : H=Y+g+w+t) (hd : H∣Y*(Y+1+g)) : False := by
  have hT₀ : 0<T := by omega
  obtain ⟨hwl,ht'⟩ := small_quotient hT hy hg hw ht he
  have h₀ : g+w+t < w^2+t*w+1 := by
    have h₀ : 4*T^11≤T^18 := by
      rw [show 18=7+11 by decide,pow_add]
      exact Nat.mul_le_mul_right _ ((show 4≤T by omega).trans (Nat.le_self_pow (by decide) _))
    have h₁ := Nat.pow_le_pow_left hwl 2
    rw [←pow_mul,show 9*2=18 by decide] at h₁
    have h₂ := ht'.trans (Nat.pow_le_pow_right hT₀ (show 2≤11 by decide))
    omega
  obtain ⟨ℓ,hℓ⟩ := (Nat.modEq_iff_dvd' h₀.le).mp (quotient_dvd hH he hd).symm
  have hℓ₀ : 0<ℓ := by
    by_contra! h
    rw [show ℓ=0 by omega,mul_zero] at hℓ
    omega
  rw [mul_comm H] at hℓ
  have h₁ : w^2+t*w+1=g+w+t+ℓ*H := by omega
  have h₂ : ℓ≤3*T^2 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hT₀ 20)
    have h₃ := Nat.pow_le_pow_left hw 2
    rw [←pow_mul] at h₃
    have h₄ := Nat.mul_le_mul ht' hw
    rw [←pow_add] at h₄
    have h₅ : t*w ≤ T^(11*2) :=
      h₄.trans (Nat.pow_le_pow_right hT₀ (by decide))
    have h₆ := Nat.mul_le_mul_left ℓ (show T^20 ≤ H by omega)
    rw [mul_assoc,←pow_add]
    rw [show 2+20=11*2 by decide]
    have : 0<T^(11*2) := by positivity
    omega
  have h₃ := resultant (eliminate hH he h₁)
  have h₄ := Nat.le_of_dvd (by positivity) h₃
  have hu : (ℓ+t)*(t^2+t^2*ℓ+ℓ^2) ≤ 52*T^8 := by
    apply (Nat.mul_le_mul (show ℓ+t≤4*T^2 by omega)
      (Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left ht' 2)
        (Nat.mul_le_mul (Nat.pow_le_pow_left ht' 2) h₂)) (Nat.pow_le_pow_left h₂ 2))).trans
    have h₅ := Nat.pow_le_pow_right hT₀ (show 6≤8 by decide)
    nlinarith only [h₅]
  have hl : 52*T^8 < w := by
    apply lt_of_lt_of_le _ hwl
    rw [pow_succ' T 8]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have := Nat.le_mul_of_pos_left (w+t) hℓ₀
  omega

end A211384Composite

#print axioms A211384Composite.resultant_bound
