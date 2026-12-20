import A211384Track22FiniteCofaceMarker

/-!
# Charging every repetition to the same earlier greedy multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem FaceMark.length (h : FaceMark p z t n i) (hp : IsPrime p) (hz : 0<z)
    (ht : IsPrime t) (hn : n<(Q p z).factorization t) :
    n+1≤(faceTrim p z i).factorization t+(multiplier (p*i)).factorization t := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have he := h.before hp' hz ht hn
  have hi := h.1
  have hd := joint_value_dvd (face_input_pos hp' hi.1)
    (mul_pos_of_step (Nat.mul_pos hp' hi.1)) (face_input_charge hp hz hi) t
  rw [faceInput,joint_value_residual (coface_free_pos hp' hi.1) (face_before_pos hp' hz)] at hd
  have h₁ := joint_value_mul (face_trim_pos hp' hz hi.2.2)
    (coface_free_pos (z:=z) hp' hi.1) t
  rw [face_trim_mul hp' hz hi.2.2] at h₁
  omega

theorem FaceMark.repeat_power (h : FaceMark p z t n i) (h' : FaceMark p z t k i)
    (hp : IsPrime p) (hz : 0<z) (ht : IsPrime t) (hn : n<(Q p z).factorization t) :
    t^(n+1-k)∣multiplier (p*i) := by
  have hl := h.length hp hz ht hn
  have hk := h'.2.1
  exact ((prime_iff.mp ht).pow_dvd_iff_le_factorization
    (mul_pos_of_step (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) h.1.1)).ne').mpr (by omega)

theorem FaceMark.strict (h : FaceMark p z t n i) (h' : FaceMark p z t k j)
    (hp : IsPrime p) (hz : 0<z) (ht : IsPrime t) (hn : n<(Q p z).factorization t)
    (hk : k≤n) (hd : ¬t^(n+1-k)∣multiplier (p*i)) : i<j := by
  have hl := h'.order h hk
  exact Nat.lt_of_le_of_ne hl fun he=>hd (h.repeat_power (he.symm ▸ h') hp hz ht hn)

end A211384Rounding
#print axioms A211384Rounding.FaceMark.length
#print axioms A211384Rounding.FaceMark.repeat_power
#print axioms A211384Rounding.FaceMark.strict
