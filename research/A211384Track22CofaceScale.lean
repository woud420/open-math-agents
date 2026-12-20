import A211384Track22CofaceInterval

/-!
# A common supplying pair forces a full factor of separation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem coface_between (hp : 0<p) (hz : 0<z) (hi : i∣v) (hv : v∣z) :
    residual (a (p*i)) (a z)∣Q p v := by
  have hh := Nat.pos_of_dvd_of_pos (Nat.dvd_trans hi hv) hz
  apply (residual_spec (positive (Nat.mul_pos hp hh))).mpr
  apply Nat.dvd_trans (divides (Nat.mul_dvd_mul_left p hi))
  rw [←quot p v]
  exact Nat.mul_dvd_mul_left _ (divides hv)

theorem coface_chain_div (hp : 0<p) (hz : 0<z) (hi : i∣v) (hv : v∣z) :
    residual (a (p*i)) (a z)∣Q p z-Q p v :=
  Nat.dvd_sub (coface_between hp hz (Nat.dvd_trans hi hv) (Nat.dvd_refl _))
    (coface_between hp hz hi hv)

theorem coface_scale {f : Nat} (hu : 0<u) (hs : 1<s) (hd : s∣residual u v)
    (he : u≤v) (hl : v<x) (hf : f∣u) (hg : f∣x) :
    2*f≤x ∧ u+f≤x ∧ u+Nat.gcd u v≤v := by
  have ha := coface_absent hu hs hd
  have hh : u<v := Nat.lt_of_le_of_ne he (fun h=>ha (by rw [h];exact Nat.dvd_refl _))
  have := Nat.le_of_dvd hu hf
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.lt_trans hh hl)) (Nat.dvd_sub hg hf)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hh)
    (Nat.dvd_sub (Nat.gcd_dvd_right u v) (Nat.gcd_dvd_left u v))
  omega

theorem Peak.coface_common (h : Peak p q z) (hi : 0< i) (hj : 0<j)
    (h₁ : i∣v) (h₂ : j∣v) (he : z=r*v) (hr : 1<r) (hv : 1<v)
    (ho : p≠2 ∨ ¬2∣r) (hd : 1<d) (hh : d∣cornerRaw p q z i j) :
    2*residual (a (p*v)) (a z)≤Q p z ∧
    Q p v+residual (a (p*v)) (a z)≤Q p z ∧
    Q p v+Nat.gcd (Q p v) (Q p (q*v))≤Q p (q*v) := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  have hv' := Nat.zero_lt_of_lt hv
  have hm : v∣z := by rw [he];exact Nat.dvd_mul_left ..
  have hl : v<z := by rw [he];exact lt_index hr hv'
  have ha := h.coface_interval hi hj (Nat.dvd_trans h₁ hm) h₂ he hr hv ho hd hh
  exact coface_scale (q_pos hp hv') hd
    (Nat.dvd_trans hh (coface_lift hp hq hi hj h₁ h₂ hv' hv' hm hm hl)) ha.1 ha.2.1
    (coface_between hp hz (Nat.dvd_refl _) hm) (coface_between hp hz hm (Nat.dvd_refl _))

end A211384Rounding
#print axioms A211384Rounding.coface_between
#print axioms A211384Rounding.coface_chain_div
#print axioms A211384Rounding.coface_scale
#print axioms A211384Rounding.Peak.coface_common
