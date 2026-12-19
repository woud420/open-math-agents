import A211384Track22Half

/-!
# Coprimality improves the bound for the product of the rounded sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t : Nat}


theorem half_fifths (hp : 1<p) (hz : 3≤z) (hg : d ∣ Q p z)
    (hn : 0<halfSide p z d) (he : Q p z ≠ 3*span p z d) :
    2*Q p z≤5*halfSide p z d := by
  have hh := twice_lower hp hz
  have hd : span p z d ∣ Q p z := Nat.lcm_dvd hg (pitch_dvd hp hz)
  have hv := Nat.pos_of_dvd_of_pos hd (q_pos (by omega) (by omega))
  rw [half_exact hp hz] at hn ⊢
  have h₁ := Nat.mod_lt (reduced p z) hv
  have h₂ := Nat.mod_add_div (reduced p z) (span p z d)
  rw [Nat.mul_comm (span p z d)] at h₂
  have h₃ : span p z d ∣ roundTo (reduced p z) (span p z d) := Nat.dvd_mul_left ..
  have h₄ := Nat.le_of_dvd hn h₃
  have hu := Nat.le_of_dvd (show 0<2*(roundTo (reduced p z) (span p z d)+span p z d)-Q p z by
      unfold roundTo
      omega)
    (Nat.dvd_sub (Nat.dvd_trans (Nat.dvd_add h₃ (Nat.dvd_refl _)) (Nat.dvd_mul_left ..)) hd)
  by_cases ht : span p z d=roundTo (reduced p z) (span p z d)
  · by_cases hl : Q p z≤2*span p z d
    · omega
    have := Nat.le_of_dvd (show 0<Q p z-2*span p z d by omega)
      (Nat.dvd_sub hd (Nat.dvd_mul_left ..))
    omega
  have := Nat.le_of_dvd (show 0<roundTo (reduced p z) (span p z d)-span p z d by omega)
    (Nat.dvd_sub h₃ (Nat.dvd_refl _))
  omega

theorem not_both_three (hg : 0<G p q z) :
    Q p z ≠ 3*span p z (G p q z) ∨ Q q z ≠ 3*span q z (G p q z) := by
  by_cases hp : Q p z = 3*span p z (G p q z)
  · right
    intro hq
    have hd : 3*G p q z ∣ G p q z := by
      apply Nat.dvd_gcd
      · rw [hp]
        exact Nat.mul_dvd_mul (Nat.dvd_refl _) (Nat.dvd_lcm_left ..)
      rw [hq]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) (Nat.dvd_lcm_left ..)
    have := Nat.le_of_dvd hg hd
    omega
  exact Or.inl hp

theorem half_product (hp : 1<p) (hq : 1<q) (hz : 3≤z)
    (hs : 0<halfSide p z (G p q z)) (ht : 0<halfSide q z (G p q z)) :
    2*(Q p z*Q q z)≤15*(halfSide p z (G p q z)*halfSide q z (G p q z)) := by
  have hg : 0<G p q z := Nat.gcd_pos_of_pos_left _ (q_pos (by omega) (by omega))
  have hd : G p q z ∣ Q p z := Nat.gcd_dvd_left ..
  have he : G p q z ∣ Q q z := Nat.gcd_dvd_right ..
  rcases not_both_three hg with h|h
  · have hh := Nat.mul_le_mul (half_fifths hp hz hd hs h) (half_third hq hz he ht)
    rw [Nat.mul_assoc 2,Nat.mul_mul_mul_comm] at hh
    exact hh
  have hh := Nat.mul_le_mul (half_third hp hz hd hs) (half_fifths hq hz he ht h)
  rw [Nat.mul_left_comm (Q p z) 2,Nat.mul_mul_mul_comm] at hh
  exact hh

end A211384Rounding
#print axioms A211384Rounding.half_fifths
#print axioms A211384Rounding.not_both_three
#print axioms A211384Rounding.half_product
