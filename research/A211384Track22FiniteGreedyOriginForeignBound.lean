import A211384Track22FiniteGreedyOriginForeign

/-!
# Charging a valuation outside the modulus to an incomparable multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_minor_bound (hj : 0<j) (he : OriginMinor z j b)
    (hb : 0<b) (_ht : Nat.Prime t)
    (hh : b.factorization t<(multiplier j).factorization t)
    (hi : 0< i) (hd : i∣z) (hn : ¬j∣i) :
    (a i).factorization t≤(modulus j).factorization t+b.factorization t*(i.log2+1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hv : i∣j
    · have hl := Nat.lt_of_le_of_ne (Nat.le_of_dvd hj hv) (fun h=>hn (by rw [h]))
      have hu : a i∣modulus j := (part_spec j j _).mp (Nat.dvd_refl _) _ hi hl hv
      exact le_trans (joint_value_dvd (positive hi) (modulus_pos _) hu t) (Nat.le_add_right ..)
    have hm := he i ⟨hi,hd,hv,hn⟩
    have h₀ := mul_pos_of_step hj
    have h₁ := mul_pos_of_step hi
    have hk := joint_value_dvd (Nat.gcd_pos_of_pos_left _ h₀) hb hm t
    rw [Nat.factorization_gcd h₀.ne' h₁.ne',Finsupp.inf_apply] at hk
    have hw : (multiplier i).factorization t≤b.factorization t :=
      (min_le_iff.mp hk).resolve_left (Nat.not_le_of_lt hh)
    have hu : (modulus i).factorization t≤
        (modulus j).factorization t+b.factorization t*i.log2 := by
      apply origin_modulus_bound hi
      intro u hu hl hd'
      exact le_trans (ih u hl hu (Nat.dvd_trans hd' hd)
        (fun h=>hn (Nat.dvd_trans h hd'))) (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (tie_log_drop hu hl hd')) _)
    rw [←multiplier_eq hi,origin_value_mul h₁ (modulus_pos _),Nat.mul_add,Nat.mul_one]
    omega

theorem origin_minor_full (hj : 0<j) (hz : 0<z) (he : OriginMinor z j b)
    (hb : 0<b) (_ht : Nat.Prime t)
    (hh : b.factorization t<(multiplier j).factorization t)
    (hi : 0< i) (hd : i∣z) (hn : ¬j∣i) :
    (a i).factorization t≤(modulus j).factorization t+b.factorization t*(z.log2+1) := by
  apply le_trans (origin_minor_bound hj he hb _ht hh hi hd hn)
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (by
    by_cases hx : i=z
    · rw [hx]
    exact (tie_log_drop hi (Nat.lt_of_le_of_ne (Nat.le_of_dvd hz hd) hx) hd).le) _)

end A211384Rounding
#print axioms A211384Rounding.origin_minor_full
