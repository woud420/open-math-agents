import A211384Track22FiniteGreedyOriginCapMargin

/-!
# The four-leaf contest survives after omitting the repeated-prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_cap_lower (hp : IsPrime p) (hz : 1<z)
    (ha : a z=modulus z) (hb : a (p*z)=modulus (p*z)) :
    a (p*z)∣originCapsGap p z*originCapsLcm p z p := by
  have hz' := Nat.zero_lt_of_lt hz
  have hv : originCapsLcm p z 1∣originCapsLcm p z p := by
    apply Finset.lcm_mono_fun
    intro j _
    rw [originLeaf,Nat.one_mul]
    exact divides (Nat.dvd_mul_left ..)
  have hw : a z∣originCapsGap p z*originCapsLcm p z p :=
    Nat.dvd_trans (dvd_of_eq (origin_caps_gap_eq hz' p).symm) (Nat.mul_dvd_mul_left _ hv)
  rw [origin_term_recover hp hz ha hb]
  apply Finset.lcm_dvd
  intro j hj
  have hh := (prime_rows_iff hz').mp hj
  by_cases he : p∣z/j
  · have hx := (hh.2.factors p he).resolve_left (Nat.ne_of_gt hp.large)
    rw [originLeaf]
    exact Nat.dvd_trans (dvd_of_eq (congrArg a
      ((congrArg (· * j) hx).trans hh.1.complement.2.2))) hw
  exact Nat.dvd_mul_left_of_dvd (Finset.dvd_lcm ((origin_caps_iff hz').mpr ⟨hh,he⟩)) _

theorem origin_cap_compare (hp : IsPrime p) (hz : 1<z)
    (ha : a z=modulus z) (hb : a (p*z)=modulus (p*z)) :
    slots p p z*(originCapsLcm p z (p*p)*originCapsLcm p z 1) <
    originCapsGap p z*(originCapsLcm p z p*originCapsLcm p z p) := by
  have hz' := Nat.zero_lt_of_lt hz
  have hp' := Nat.zero_lt_of_lt hp.large
  have hv : originCapsLcm p z (p*p)∣K p (p*z)*a (p*z) := by
    apply Nat.dvd_trans _ (origin_crown_bound hp hp hz ha hb hb)
    exact Finset.lcm_dvd (fun _ hi=>Finset.dvd_lcm (Finset.filter_subset _ _ hi))
  have hw := Nat.le_of_dvd (Nat.mul_pos (pitch_pos hp.large (Nat.mul_pos hp' hz'))
    (positive (Nat.mul_pos hp' hz'))) hv
  have ht := Nat.le_of_dvd (Nat.mul_pos (origin_caps_gap_pos hz' p) (origin_caps_lcm_pos hz' p hp'))
    (origin_cap_lower hp hz ha hb)
  have hu := Nat.mul_lt_mul_of_pos_right (coface_price hp.large hp.large hz').1
    (Nat.mul_pos (positive hz') (positive (Nat.mul_pos hp' hz')))
  rw [←Nat.mul_assoc (Q p z),quot] at hu
  apply Nat.lt_of_mul_lt_mul_right (a:=originCapsGap p z)
  apply lt_of_lt_of_le _ (by convert Nat.mul_le_mul ht ht using 1 <;> ac_rfl)
  apply lt_of_le_of_lt _ hu
  conv => rhs;arg 2;arg 1;rw [←origin_caps_gap_eq hz' p]
  convert Nat.mul_le_mul_left (slots p p z)
    (Nat.mul_le_mul_right (originCapsGap p z*originCapsLcm p z 1) hw) using 1 <;> ac_rfl

end A211384Rounding
#print axioms A211384Rounding.origin_cap_compare
#print axioms A211384Rounding.origin_cap_lower
