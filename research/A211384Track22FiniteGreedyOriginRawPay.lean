import A211384Track22FiniteGreedyOriginRawChain

/-!
# Only a single product of incomparable gcds is needed for every retained divisor family
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_trim_capture (hz : 0<z) (hi : 0< i) (hd : i∣z) (b : Nat) :
    originTrimTrunk z b i∣modulus i ∧ originTrimClean z b i∣a i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hh : originTrimTrunk z b i∣modulus i := by
      have hv : 0<originTrimTrunk z b i := Finset.prod_pos fun _ _=>origin_trim_pos ..
      apply (Nat.factorization_prime_le_iff_dvd hv.ne' (modulus_pos i).ne').mp
      intro t _
      rcases origin_trim_select (b:=b) hz hi hd t with he|⟨u,hu,he⟩
      · rw [he];exact Nat.zero_le _
      have h₀ : a u∣modulus i :=
        (part_spec i i _).mp (Nat.dvd_refl _) _ hu.1 hu.2.1 hu.2.2
      rw [he]
      have hp : 0<originTrimClean z b u := Finset.prod_pos fun _ _=>origin_trim_pos ..
      exact joint_value_dvd hp (modulus_pos _) (Nat.dvd_trans
        (ih u hu.2.1 hu.1 (Nat.dvd_trans hu.2.2 hd)).2 h₀) t
    refine ⟨hh,?_⟩
    rw [originTrimClean,←Nat.insert_self_properDivisors hi.ne',
      Finset.prod_insert Nat.self_notMem_properDivisors,←multiplier_eq hi]
    exact Nat.mul_dvd_mul (Nat.dvd_trans (origin_raw_deduct ..).1 (origin_raw_step hi b).1) hh

theorem origin_raw_compare {l : Finset Nat} (hl : l⊆z.properDivisors) (b : Nat) :
    (∏ i∈l,originRaw b i)∣(∏ i∈l,originTrim z b i)*originRawBill z b := by
  apply Nat.dvd_trans _ (Nat.mul_dvd_mul_left _
    (Finset.prod_dvd_prod_of_subset _ _ (originShareBill z b) hl))
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_dvd_prod_of_dvd
  exact (fun _ _=>(origin_raw_deduct ..).2)

theorem origin_raw_cover (hz : 0<z) (hi : 0< i) (hd : i∣z) (b : Nat) :
    originRawTrunk b i∣modulus i*originRawBill z b := by
  have hv : i.properDivisors⊆z.properDivisors := by
    intro u hu
    have hx := (corner_row_iff hi).mp hu
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_trans hx.2.2 hd,
      lt_of_lt_of_le hx.2.1 (Nat.le_of_dvd hz hd)⟩
  exact Nat.dvd_trans (origin_raw_compare hv b)
    (Nat.mul_dvd_mul_right (origin_trim_capture hz hi hd b).1 _)

theorem origin_raw_cover_all (hz : 0<z) (hi : 0< i) (hd : i∣z) (b : Nat) :
    originRawClean b i∣a i*originRawBill z b := by
  rw [origin_raw_clean_eq hi,←multiplier_eq hi,Nat.mul_assoc]
  exact Nat.mul_dvd_mul (origin_raw_step hi b).1 (origin_raw_cover hz hi hd b)

end A211384Rounding
#print axioms A211384Rounding.origin_raw_cover_all
#print axioms A211384Rounding.origin_raw_cover
