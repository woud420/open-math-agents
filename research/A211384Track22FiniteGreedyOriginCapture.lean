import A211384Track22FiniteGreedyOriginPure

/-!
# Tight comparison with the product of surviving multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem OriginLaminar.capture (hm : OriginLaminar z b) (hb : 0<b)
    (hi : 0< i) (hd : i∣z) :
    originTrunk b i∣modulus i ∧ originClean b i∣a i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hh : originTrunk b i∣modulus i := by
      have hv : 0<originTrunk b i :=
        Finset.prod_pos fun _ hu=>origin_pure_pos ((corner_row_iff hi).mp hu).1 _
      apply (Nat.factorization_prime_le_iff_dvd hv.ne' (modulus_pos i).ne').mp
      intro t _
      rcases hm.select hb hi hd t with he|⟨u,hu,he⟩
      · rw [he];exact Nat.zero_le _
      have h₀ : a u∣modulus i :=
        (part_spec i i _).mp (Nat.dvd_refl _) _ hu.1 hu.2.1 hu.2.2
      rw [he]
      exact joint_value_dvd (origin_clean_pos ..) (modulus_pos _)
        (Nat.dvd_trans (ih u hu.2.1 hu.1 (Nat.dvd_trans hu.2.2 hd)).2 h₀) t
    refine ⟨hh,?_⟩
    rw [origin_clean_eq hi,←multiplier_eq hi]
    exact Nat.mul_dvd_mul (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)) hh

theorem origin_pure_product (hd : i∣j) (hj : 0<j) (b : Nat) :
    (∏ u∈j.divisors \ i.divisors,originPure b u) * originClean b i = originClean b j :=
  Finset.prod_sdiff (Nat.divisors_subset_of_dvd hj.ne' hd)

theorem OriginLaminar.cover (hm : OriginLaminar z b) (hb : 0<b)
    (hi : 0< i) (hd : i∣z) :
    originClean b i ∣ a i ∧ a i ∣ originClean b i * b^(i.log2+1) :=
  ⟨(hm.capture hb hi hd).2,(origin_clean_above hi b).2⟩

end A211384Rounding
#print axioms A211384Rounding.OriginLaminar.capture
#print axioms A211384Rounding.OriginLaminar.cover
