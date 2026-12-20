import A211384Track22FiniteCornerEscape

/-!
# Coprime complementary factors at any full pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem CornerIndex.complement (h : CornerIndex z i) :
    1<z/i ∧ z/i∣z ∧ z/i*i=z := by
  have he := Nat.div_mul_cancel h.2.2
  have hu := h.2.1
  exact ⟨Nat.lt_of_mul_lt_mul_right (by rw [Nat.one_mul,he];exact hu),
    Nat.div_dvd_of_dvd h.2.2,he⟩

theorem CornerIndex.sep (hi : CornerIndex z i) (hj : CornerIndex z j)
    (he : Nat.lcm i j=z) :
    ¬i∣j ∧ ¬j∣i ∧ Nat.Coprime (z/i) (z/j) := by
  have hz := Nat.zero_lt_of_lt hi.2.1
  refine ⟨fun hd=>Nat.not_le_of_lt hj.2.1 (Nat.le_of_dvd hj.1
    (by rw [←he];exact Nat.lcm_dvd hd (Nat.dvd_refl _))),
    fun hd=>Nat.not_le_of_lt hi.2.1 (Nat.le_of_dvd hi.1
      (by rw [←he];exact Nat.lcm_dvd (Nat.dvd_refl _) hd)),?_⟩
  let d := Nat.gcd (z/i) (z/j)
  have hd : d∣z := Nat.dvd_trans (Nat.gcd_dvd_left ..) hi.complement.2.1
  have ht : z∣z/d := by
    conv_lhs => rw [←he]
    apply Nat.lcm_dvd
    · apply (Nat.dvd_div_iff_mul_dvd hd).mpr
      exact Nat.dvd_trans (Nat.mul_dvd_mul_right (Nat.gcd_dvd_left ..) _)
        (by rw [hi.complement.2.2])
    apply (Nat.dvd_div_iff_mul_dvd hd).mpr
    exact Nat.dvd_trans (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right ..) _)
      (by rw [hj.complement.2.2])
  have hg := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hz hd) (Nat.pos_of_dvd_of_pos hd hz)) ht
  have hu := Nat.mul_le_mul_left d hg
  rw [Nat.mul_div_cancel' hd] at hu
  have hh : d≤1 := Nat.le_of_mul_le_mul_right (by rw [Nat.one_mul];exact hu) hz
  change d=1
  have := Nat.pos_of_dvd_of_pos hd hz
  omega

end A211384Rounding
#print axioms A211384Rounding.CornerIndex.complement
#print axioms A211384Rounding.CornerIndex.sep
