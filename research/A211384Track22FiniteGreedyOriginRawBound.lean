import A211384Track22FiniteGreedyOriginRawColumn

/-!
# Two-sided multiplicative comparison using the same aggregate collision product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_raw_lower (hz : 0<z) (hp : IsPrime p) (hi : 0< i) (hd : p*i∣z) (b : Nat) :
    originRawColumn b p i ≤ Q p i*(originRawBill z b*originQuadD b i) ∧
    originRawStem b p i ≤ K p i*(originRawBill z b*originQuadD b i) := by
  have hx := Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi
  have hh := origin_raw_clean_above hi b
  have hv := Nat.le_of_dvd (Nat.mul_pos (origin_raw_clean_pos i b) (origin_quad_positive b i)) hh.2
  have ht := Nat.le_of_dvd (Nat.mul_pos (positive hx) (origin_raw_bill_pos z b))
    (origin_raw_cover_all hz hx hd b)
  have hu := Nat.le_of_dvd (Nat.mul_pos (modulus_pos _) (origin_raw_bill_pos z b))
    (origin_raw_cover hz hx hd b)
  rw [←origin_raw_column_eq hp hi,←quot p i] at ht
  rw [←origin_raw_stem_eq hp hi,←pitch hp.large hi] at hu
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (origin_raw_clean_pos i b)
    apply le_trans ht
    convert Nat.mul_le_mul_right (originRawBill z b) (Nat.mul_le_mul_left (Q p i) hv)
      using 1 <;> ac_rfl
  apply Nat.le_of_mul_le_mul_right _ (origin_raw_clean_pos i b)
  apply le_trans hu
  convert Nat.mul_le_mul_right (originRawBill z b) (Nat.mul_le_mul_left (K p i) hv) using 1 <;> ac_rfl

theorem origin_raw_upper (hz : 0<z) (hp : IsPrime p) (hi : 0< i) (hd : p*i∣z) (b : Nat) :
    Q p i ≤ originRawColumn b p i*(originRawBill z b*originQuadD b (p*i)) ∧
    K p i ≤ originRawStem b p i*(originRawBill z b*originQuadD b (p*i)) := by
  have hx := Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi
  have hv := Nat.le_of_dvd (Nat.mul_pos (positive hi) (origin_raw_bill_pos z b))
    (origin_raw_cover_all hz hi (Nat.dvd_trans (Nat.dvd_mul_left ..) hd) b)
  have hh := origin_raw_clean_above hx b
  have ht := Nat.le_of_dvd (Nat.mul_pos (origin_raw_clean_pos (p*i) b)
      (origin_quad_positive b (p*i))) hh.2
  have hu := Nat.le_of_dvd (Nat.mul_pos
    (show 0<originRawTrunk b (p*i) from Finset.prod_pos (fun _ _=>origin_raw_pos ..))
    (Nat.pow_pos (Nat.lcmUpto_pos b))) hh.1
  have hs := Nat.pow_le_pow_right (Nat.lcmUpto_pos b) (Nat.le_succ (p*i).log2)
  have hu' := le_trans hu (Nat.mul_le_mul_left _ hs)
  change modulus (p*i)≤originRawTrunk b (p*i)*originQuadD b (p*i) at hu'
  rw [←origin_raw_column_eq hp hi,←quot p i] at ht
  rw [←origin_raw_stem_eq hp hi,←pitch hp.large hi] at hu'
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (positive hi)
    apply le_trans ht
    convert Nat.mul_le_mul_right (originQuadD b (p*i)) (Nat.mul_le_mul_left (originRawColumn b p i) hv)
      using 1 <;> ac_rfl
  apply Nat.le_of_mul_le_mul_right _ (positive hi)
  apply le_trans hu'
  convert Nat.mul_le_mul_right (originQuadD b (p*i)) (Nat.mul_le_mul_left (originRawStem b p i) hv)
    using 1 <;> ac_rfl

end A211384Rounding
#print axioms A211384Rounding.origin_raw_lower
#print axioms A211384Rounding.origin_raw_upper
