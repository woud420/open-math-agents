import A211384Track22OriginCornerJoint
import A211384Track22JointProject

/-!
# Strict separation on every eligible multiple of a supplying index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem coface_absent (hu : 0<u) (hd : 1<d) (hh : d∣residual u v) : ¬u∣v := by
  intro hv
  have := Nat.eq_one_of_dvd_one (Nat.dvd_trans hh
    ((residual_spec hu).mpr (by rwa [Nat.one_mul] : u∣1*v)))
  omega

theorem coface_lift (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j)
    (h₁ : i∣u) (h₂ : j∣v) (hu : 0<u) (hv : 0<v)
    (hu' : u∣z) (hv' : v∣z) (hl : v<z) :
    cornerRaw p q z i j ∣ residual (Q p u) (Q p (q*v)) := by
  have hh := Nat.mul_pos (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hq hj))
  have he := Nat.mul_pos (positive (Nat.mul_pos hp hu)) (positive (Nat.mul_pos hq hv))
  exact Nat.dvd_trans (corner_restrict hh he (Nat.mul_dvd_mul
    (divides (Nat.mul_dvd_mul_left p h₁)) (divides (Nat.mul_dvd_mul_left q h₂)))
    (Nat.dvd_refl (a z*modulus (p*q*z)))) (corner_raw_direct hp hq hu hv hu' hv' hl)

theorem Peak.coface_strict (h : Peak p q z) (hi : 0< i) (hj : 0<j)
    (h₁ : i∣z) (h₂ : j∣v) (he : z=r*v) (hr : 1<r) (hv : 0<v)
    (ho : p≠2 ∨ ¬2∣r) (hd : 1<d) (hh : d∣cornerRaw p q z i j) :
    Q p (q*v)<Q p z := by
  subst z
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have ha := coface_lift hp hq hi hj h₁ h₂ (Nat.zero_lt_of_lt h.base) hv
    (Nat.dvd_refl _) (Nat.dvd_mul_left ..) (lt_index hr hv)
  exact Nat.lt_of_le_of_ne (h.joint_project hr ho hv)
    (fun he=>coface_absent (q_pos hp (Nat.zero_lt_of_lt h.base)) hd
      (Nat.dvd_trans hh ha) (by rw [he];exact Nat.dvd_refl _))

theorem Peak.coface_interval (h : Peak p q z) (hi : 0< i) (hj : 0<j)
    (h₁ : i∣z) (h₂ : j∣v) (he : z=r*v) (hr : 1<r) (hv : 1<v)
    (ho : p≠2 ∨ ¬2∣r) (hd : 1<d) (hh : d∣cornerRaw p q z i j) :
    Q p v≤Q p (q*v) ∧ Q p (q*v)<Q p z ∧
    Q p v+residual (a (p*v)) (a z)≤Q p z := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hv' := Nat.zero_lt_of_lt hv
  have hl : v<z := by rw [he];exact lt_index hr hv'
  have he₁ := h.before p q v h.pair hv (Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos hp hq))
  have he₂ := h.coface_strict hi hj h₁ h₂ he hr hv' ho hd hh
  refine ⟨he₁,he₂,?_⟩
  have hm : v∣z := by rw [he];exact Nat.dvd_mul_left ..
  have hs := positive (Nat.mul_pos hp hv')
  have ha : residual (a (p*v)) (a z) ∣ Q p v :=
    (residual_spec hs).mpr (by
      rw [←quot p v];exact Nat.mul_dvd_mul_left _ (divides hm))
  have hb : residual (a (p*v)) (a z) ∣ Q p z :=
    (residual_spec hs).mpr (by
      rw [quot];exact divides (Nat.mul_dvd_mul_left _ hm))
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt he₁ he₂)) (Nat.dvd_sub hb ha)
  omega

end A211384Rounding
#print axioms A211384Rounding.coface_absent
#print axioms A211384Rounding.coface_lift
#print axioms A211384Rounding.Peak.coface_strict
#print axioms A211384Rounding.Peak.coface_interval
