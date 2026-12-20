import A211384Track22FiniteGreedyOriginColumn

/-!
# Prime quotients lie between retained multiplier products up to logarithmic losses
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem OriginLaminar.column (hm : OriginLaminar z b) (hb : 0<b)
    (hp : IsPrime p) (hi : 0< i) (hd : p*i∣z) :
    originColumn b p i ∣ Q p i*b^(i.log2+1) ∧
    Q p i ∣ originColumn b p i*b^((p*i).log2+1) := by
  have hv := Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi
  obtain ⟨h₁,h₂⟩ := hm.cover hb hi (Nat.dvd_trans (Nat.dvd_mul_left ..) hd)
  obtain ⟨h₃,h₄⟩ := hm.cover hb hv hd
  constructor
  · apply Nat.dvd_of_mul_dvd_mul_right (origin_clean_pos i b)
    rw [origin_column_eq hp hi,Nat.mul_right_comm (Q p i),Nat.mul_assoc (Q p i)]
    apply Nat.dvd_trans h₃
    rw [←quot]
    exact Nat.mul_dvd_mul_left _ h₂
  apply Nat.dvd_of_mul_dvd_mul_right (positive hi)
  rw [quot,Nat.mul_right_comm (originColumn ..)]
  apply Nat.dvd_trans h₄
  rw [←origin_column_eq hp hi]
  exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left _ h₁) _

theorem OriginLaminar.stem (hm : OriginLaminar z b) (hb : 0<b)
    (hp : IsPrime p) (hi : 0< i) (hd : p*i∣z) :
    originStem b p i ∣ K p i*b^(i.log2+1) ∧
    K p i ∣ originStem b p i*b^(p*i).log2 := by
  have hv := Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi
  obtain ⟨h₁,h₂⟩ := hm.cover hb hi (Nat.dvd_trans (Nat.dvd_mul_left ..) hd)
  have h₃ := (hm.capture hb hv hd).1
  have h₄ := (origin_clean_above hv b).1
  constructor
  · apply Nat.dvd_of_mul_dvd_mul_right (origin_clean_pos i b)
    rw [origin_stem_eq hp hi,Nat.mul_right_comm (K p i),Nat.mul_assoc (K p i)]
    apply Nat.dvd_trans h₃
    rw [←pitch hp.large hi]
    exact Nat.mul_dvd_mul_left _ h₂
  apply Nat.dvd_of_mul_dvd_mul_right (positive hi)
  rw [pitch hp.large hi,Nat.mul_right_comm (originStem ..)]
  apply Nat.dvd_trans h₄
  rw [←origin_stem_eq hp hi]
  exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left _ h₁) _

end A211384Rounding
#print axioms A211384Rounding.OriginLaminar.column
#print axioms A211384Rounding.OriginLaminar.stem
