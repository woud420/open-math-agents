import A211384CompositeTop

/-!
# Stronger separation for the two successive quotient gaps

At g,w≤T³/32 and T⁵≤Y one has w≥32tT² and t,ℓ≤3T. Keeping the
factor ℓw on the left of the resultant gives the opposing estimate
w≤20tT². This allows an exponent of 3/5 for the quotient gap.
-/

namespace A211384Composite
set_option maxHeartbeats 1700000

variable {T Y g w t H ℓ : ℕ}

private theorem sharp_lower (hT : 5≤T) (hy : T^5 ≤ Y)
    (hg : 32*g≤T^3) (_ht : 0<t) (he : g*w=1+t*Y) :
    32*(t*T^2) ≤ w := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0<T) 3)
  calc
    _ = 32*(t*T^5) := by ring
    _ ≤ 32*(t*Y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hy)
    _ ≤ 32*(g*w) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by rw [←mul_assoc];exact Nat.mul_le_mul_right _ hg

theorem sharp_constraints (hT : 5≤T) (hy : T^5 ≤ Y)
    (hg : 32*g≤T^3) (hw : 32*w≤T^3) (ht : 0<t) (he : g*w=1+t*Y) :
    t≤T ∧ (t+1)^2 < g ∧ g+w+t ≤ Y := by
  have hT₀ : 0<T := by omega
  have hw' := sharp_lower hT hy hg ht he
  have hg' := sharp_lower (w:=g) hT hy hw ht (by rwa [mul_comm g w] at he)
  have ht' : t≤T := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hT₀ 2)
    rw [←pow_succ',show 2+1=3 by decide]
    omega
  have ht₁ := Nat.le_self_pow (by decide : 3≠0) T
  have ht₂ : T^3≤T^5 := Nat.pow_le_pow_right hT₀ (by decide)
  have ht₃ : T+T≤T^3 := by
    rw [pow_succ']
    have h := Nat.mul_le_mul_left T ((show 2≤T by omega).trans (Nat.le_self_pow (by decide : 2≠0) T))
    omega
  refine ⟨ht',?_,by omega⟩
  have h₁ := Nat.le_mul_of_pos_left (T^2) ht
  nlinarith only [Nat.pow_le_pow_left (show t+1≤2*T by omega) 2,hg',h₁,pow_pos hT₀ 2]

private theorem sharp_upper (_hT : 5≤T) (ht : 0<t) (ht' : t≤T)
    (hℓ : 0<ℓ) (hℓ' : ℓ≤3*T)
    (hd : ℓ*(w+t)+t ∣ (ℓ+t)*(t^2+t^2*ℓ+ℓ^2)) : w≤20*(t*T^2) := by
  have h₁ : t^2+t^2*ℓ+ℓ^2 ≤ ℓ*(5*(t*T)) := by
    have h₂ : t^2≤t*T := by rw [sq]; exact Nat.mul_le_mul_left t ht'
    have h₃ : ℓ≤3*(t*T) := hℓ'.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ ht))
    nlinarith only [Nat.le_mul_of_pos_left (t^2) hℓ, Nat.mul_le_mul_left ℓ h₂,
      Nat.mul_le_mul_left ℓ h₃]
  apply Nat.le_of_mul_le_mul_left _ hℓ
  calc
    _ ≤ ℓ*(w+t)+t := (Nat.mul_le_mul_left ℓ (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    _ ≤ _ := Nat.le_of_dvd (by positivity) hd
    _ ≤ 4*T*(ℓ*(5*(t*T))) := Nat.mul_le_mul (by omega) h₁
    _ = _ := by ring

theorem sharp_resultant (hT : 5≤T) (hy : T^5 ≤ Y)
    (hg : 32*g≤T^3) (hw : 32*w≤T^3) (ht : 0<t) (he : g*w=1+t*Y)
    (hH : H=Y+g+w+t) (hd : H∣Y*(Y+1+g)) : False := by
  have hT₀ : 0<T := by omega
  have hwl := sharp_lower hT hy hg ht he
  obtain ⟨ht',_,_⟩ := sharp_constraints hT hy hg hw ht he
  have h₀ : g+w+t < w^2+t*w+1 := by
    have h₀ : 4*T^3≤T^4 := by
      rw [pow_succ' T 3]
      exact Nat.mul_le_mul_right _ (by omega)
    have h₁ := Nat.pow_le_pow_left (show T^2≤w by
      have := Nat.le_mul_of_pos_left (T^2) ht
      omega) 2
    rw [←pow_mul,show 2*2=4 by decide] at h₁
    have h₂ := ht'.trans (Nat.le_self_pow (show 3≠0 by decide) _)
    omega
  obtain ⟨ℓ,hℓ⟩ := (Nat.modEq_iff_dvd' h₀.le).mp (quotient_dvd hH he hd).symm
  have hℓ₀ : 0<ℓ := by
    by_contra! h
    rw [show ℓ=0 by omega,mul_zero] at hℓ
    omega
  rw [mul_comm H] at hℓ
  have h₁ : w^2+t*w+1=g+w+t+ℓ*H := by omega
  have h₂ : ℓ≤3*T := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hT₀ 5)
    have h₃ := Nat.pow_le_pow_left (show w≤T^3 by omega) 2
    rw [←pow_mul] at h₃
    have h₄ := Nat.mul_le_mul ht' (show w≤T^3 by omega)
    rw [←pow_succ'] at h₄
    have h₅ : t*w ≤ T^(3*2) :=
      h₄.trans (Nat.pow_le_pow_right hT₀ (by decide))
    have h₆ := Nat.mul_le_mul_left ℓ (show T^5 ≤ H by omega)
    rw [mul_assoc,←pow_succ',show 5+1=3*2 by decide]
    have : 0<T^(3*2) := by positivity
    omega
  have h₃ := sharp_upper hT ht ht' hℓ₀ h₂ (resultant (eliminate hH he h₁))
  have : 0<t*T^2 := by positivity
  omega

end A211384Composite

#print axioms A211384Composite.sharp_resultant
