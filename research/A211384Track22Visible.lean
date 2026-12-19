import A211384Track22Change

/-!
# Detecting a unit with the original inequality at a comparable pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem quotient_reset_iff (hp : 1<p) (hz : 0<z) :
    Q p z=K p z ↔ a (p*z)=modulus (p*z) := by
  refine ⟨fun he => ?_,reset_quotient⟩
  rw [←quot p z,he,pitch hp hz]

theorem vanishes (hp : 1<p) (hz : 3≤z) (hd : Q p z ∣ Q q z)
    (hn : a (p*z)≠modulus (p*z)) : halfSide p z (G p q z)=0 := by
  have hg : G p q z=Q p z := Nat.gcd_eq_left hd
  have hp' := pitch_dvd hp hz
  have hv := Nat.le_of_dvd (q_pos (by omega : 0<p) (by omega : 0<z)) hp'
  have he : Q p z≠K p z := fun h => hn ((quotient_reset_iff hp (by omega)).mp h)
  rw [hg]
  apply (half_zero_iff hp hz (Nat.dvd_refl _)).mpr
  refine ⟨?_,by omega⟩
  exact Nat.dvd_antisymm (Nat.dvd_lcm_left ..) (Nat.lcm_dvd (Nat.dvd_refl _) hp')

theorem Crossing.detect_base (h : Crossing p q z)
    (he : halfSide p z (G p q z)=0 ∨ halfSide q z (G p q z)=0) :
    (∃ d, d ∣ a z ∧ ¬(test p q z).fits (proposal a z d z)) ↔
      a z=a (z-1)+1 := by
  have hz := h.hz
  rw [h.full_iff (by omega) (Nat.le_refl _),unitBound,Nat.sub_self,Nat.add_zero]
  refine ⟨fun hh => hh.1,fun hh => ⟨hh,?_⟩⟩
  change ¬ (test p q z).left ≤ T p q z*(halfSide p z (G p q z)*halfSide q z (G p q z)*a z)
  have := h.positive_left
  rcases he with he|he <;> simp [he] <;> omega

theorem Peak.original_iff (h : Peak p q z) (hz : 3≤z) (hd : Q p z ∣ Q q z)
    (hn : a (p*z)≠modulus (p*z)) :
    (∃ d, d ∣ a z ∧ ¬(test p q z).fits (proposal a z d z)) ↔ a z=a (z-1)+1 :=
  (h.crossing hz).detect_base (.inl (vanishes h.pair.left.large hz hd hn))

theorem Peak.repeated_power_iff (h : Peak p p z) (hz : 3≤z) (hc : ¬IsPrime z)
    (hp : hasPower (Q p z)) :
    (∃ d, d ∣ a z ∧ ¬(test p p z).fits (proposal a z d z)) ↔ a z=a (z-1)+1 :=
  h.original_iff hz (Nat.dvd_refl _) (h.repeated hc hp)

end A211384Rounding
#print axioms A211384Rounding.quotient_reset_iff
#print axioms A211384Rounding.vanishes
#print axioms A211384Rounding.Crossing.detect_base
#print axioms A211384Rounding.Peak.original_iff
#print axioms A211384Rounding.Peak.repeated_power_iff
