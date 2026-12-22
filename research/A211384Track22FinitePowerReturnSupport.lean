import A211384Track22FinitePowerFirstReturn

/-!
# Every prime in a return is absent from some earlier ratio

A prime r dividing the term at j has its full power at a
maximal proper divisor y. Thus r cannot divide the scale ratio
there. The index y can be chosen so that j/y is prime.
-/

namespace A211384Rounding.PowerLoss

variable {p j r u v w d y z e : ℕ}

theorem lost_factor (hj : 1 < j) (hf : a j = modulus j)
    (hr : 1 < r) (hd : r ∣ a j) :
    ∃ y, 1 < y ∧ y < j ∧ y ∣ j ∧ ¬r * a y ∣ a j := by
  have hj' := positive (show 0 < j by omega)
  have hd' := Nat.le_of_dvd hj' hd
  have hw : a j / r < a j := Nat.div_lt_self hj' hr
  have hv : 0 < a j / r := Nat.div_pos hd' (by omega)
  by_contra! he
  have h : a j ∣ a j / r := by
    conv => lhs;rw [hf]
    apply (part_spec j j _).mpr
    intro d hd₀ hlt hdiv
    by_cases hh : d = 1
    · rw [hh,show a 1=1 by decide]
      exact Nat.one_dvd _
    exact Nat.dvd_div_of_mul_dvd (he d (by omega) hlt hdiv)
  exact Nat.not_dvd_of_pos_of_lt hv hw h

theorem lift_max (hj : 1 < j) (hy : 1 < y) (hl : y < j) (hd : y ∣ j) :
    ∃ v z, v.Prime ∧ v*z = j ∧ y ∣ z ∧ z < j ∧ 1 < z := by
  obtain ⟨w,hw⟩ := hd
  have hw' : w ≠ 1 := by intro he;rw [he,Nat.mul_one] at hw;omega
  obtain ⟨v,hv,u,hu⟩ := Nat.exists_prime_and_dvd hw'
  have he : v*(y*u) = j := by rw [hw,hu,Nat.mul_left_comm]
  have h₁ : 0 < y*u := Nat.pos_of_mul_pos_left (he.symm ▸ (by omega : 0 < j) : 0 < v*(y*u))
  have h₂ := Nat.le_mul_of_pos_right y (Nat.pos_of_mul_pos_left h₁)
  have h₃ := lt_index hv.one_lt h₁
  exact ⟨v,y*u,hv,he,Nat.dvd_mul_right ..,by omega,by omega⟩

theorem absent_max (hj : 1 < j) (hf : a j = modulus j)
    (hr : 1 < r) (hd : r ∣ a j) :
    ∃ v z, v.Prime ∧ v*z = j ∧ 1 < z ∧ z < j ∧ ¬r * a z ∣ a j := by
  obtain ⟨y,hy,hl,hdy,he⟩ := lost_factor hj hf hr hd
  obtain ⟨v,z,hv,hz,hyz,hz',hz''⟩ := lift_max hj hy hl hdy
  refine ⟨v,z,hv,hz,hz'',hz',?_⟩
  exact fun h => he (Nat.dvd_trans (Nat.mul_dvd_mul_left _ (divides hyz)) h)

theorem two_factor_modulus (hv : v.Prime) :
    modulus (v*2) ∣ a v*3 := by
  apply (part_spec _ _ _).mpr
  intro d hd hl hdiv
  by_cases hh : v ∣ d
  · obtain ⟨m,hm⟩ := hh
    have hm₁ := Nat.pos_of_mul_pos_left (hm ▸ hd : 0 < v*m)
    rw [hm] at hl
    have hm₂ := Nat.lt_of_mul_lt_mul_left hl
    rw [hm,show m=1 by omega,Nat.mul_one]
    exact Nat.dvd_mul_right ..
  have hc := hv.coprime_iff_not_dvd.mpr hh
  have hh' := hc.symm.dvd_of_dvd_mul_left hdiv
  have h₂ := divides hh'
  rw [show a 2=3 by decide] at h₂
  exact Nat.dvd_trans h₂ (Nat.dvd_mul_left ..)

theorem avoid_two (hv : v.Prime) : a (v*2) ≤ 2*a (v*2-1) := by
  by_cases hv₂ : v=2
  · subst v;decide
  have := hv.two_le
  have hp := prime_step (prime_iff.mpr hv) (by omega)
  have ha := strict_index (show 2*(v-1)<v*2-1 by omega)
  have hb := divides (Nat.dvd_mul_left (v-1) 2)
  have hc := strict_index (show v-1 < 2*(v-1) by omega)
  obtain ⟨k,hk⟩ := hb
  have hh : 1 < k := Nat.lt_of_mul_lt_mul_left
    (show a (v-1)*1 < a (v-1)*k by rwa [Nat.mul_one,← hk])
  have h₁ := Nat.mul_le_mul_left (a (v-1)) hh
  have h₂ := above (show 1 < v-1 by omega)
  by_contra! hg
  have h₃ := reset_modulus (by omega) hg
  have h₄ := Nat.le_of_dvd (Nat.mul_pos (positive hv.pos) (by decide : 0 < 3))
    (two_factor_modulus hv)
  omega

theorem FirstReturn.avoid (h : FirstReturn p j)
    (hr : 1 < r) (hd : r ∣ a j) :
    ∃ v z, v.Prime ∧ v*z = j ∧ 3 ≤ z ∧ z < j ∧
      ¬r ∣ Q v z ∧ scaleRatio p z ∣ Q v z ∧ 1 < scaleRatio p z := by
  have hj := h.large
  obtain ⟨v,z,hv,hz,h₁,h₂,h₃⟩ := absent_max (by omega) h.full hr hd
  have ht : z ∣ j := ⟨v,by rw [Nat.mul_comm, hz]⟩
  have hw := h.support ht
  have he := quot v z
  rw [hz] at he
  rw [← he] at hw h₃
  have h₄ : z ≠ 2 := by
    intro e
    rw [e] at hz
    have ha := avoid_two hv
    rw [hz] at ha
    exact h.rise.not_ge ha
  exact ⟨v,z,hv,hz,by omega,h₂,fun ha => h₃ (Nat.mul_dvd_mul ha (dvd_refl _)),
    Nat.dvd_of_mul_dvd_mul_right (positive (by omega : 0 < z)) hw,
    h.prior z (by omega) h₂⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.FirstReturn.avoid
