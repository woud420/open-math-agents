import A211384Track22FiniteGreedyOriginOutsideBill

/-!
# A bound on each stripped branch in terms of the number of added primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {D : Nat→Nat}

def OriginDepth (D : Nat→Nat) (b q k : Nat) :=
  ∀ i,0< i → a (q*i)∣originBranch D (q*i)*b^(i.log2+1+k)

theorem OriginStrip.depth_succ (h : OriginStrip D b) (hq : 0<q) (hp : IsPrime p)
    (hq' : q=1 ∨ q=p) (hx : OriginDepth D b q k) : OriginDepth D b (p*q) (k+1) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hv := Nat.mul_pos hq hi
    have ht := Nat.mul_pos hp' hv
    rw [Nat.mul_assoc p q]
    have hw : A211384Rounding.modulus (p*(q*i))∣originBranchMod D (p*(q*i))*b^(i.log2+1+k) := by
      apply (part_spec ..).mpr
      intro u hu hl hd
      have hf : ∀ v,0<v → v<p*(q*i) → v∣p*(q*i) →
          originBranch D v∣originBranchMod D (p*(q*i)) :=
        (origin_branch_spec ht).mp (Nat.dvd_refl _)
      by_cases hh : u∣q*i
      · exact Nat.dvd_trans (divides hh) (Nat.dvd_trans (hx i hi)
        (Nat.mul_dvd_mul (hf _ hv (by simpa using Nat.mul_lt_mul_of_pos_right hp.large hv)
          (Nat.dvd_mul_left ..)) (Nat.dvd_refl _)))
      have he : p∣u := by
        by_contra hn
        exact hh (((prime_iff.mp hp).coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left hd)
      obtain ⟨v,rfl⟩ := he
      have hd' := Nat.dvd_of_mul_dvd_mul_left hp' hd
      have hn := Nat.lt_of_mul_lt_mul_left hl
      by_cases hj : q∣v
      · obtain ⟨j,rfl⟩ := hj
        have hh' := Nat.lt_of_mul_lt_mul_left hn
        have hh'' := Nat.dvd_of_mul_dvd_mul_left hq hd'
        have hj' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hu)
        rw [←Nat.mul_assoc]
        apply Nat.dvd_trans (ih j hh' hj')
        rw [Nat.mul_assoc p]
        exact Nat.mul_dvd_mul (hf _ hu hl hd) (pow_dvd_pow _ (by
          have := tie_log_drop hj' hh' hh''
          omega))
      exfalso
      rcases hq' with hq'|hq'
      · exact hj (hq' ▸ Nat.one_dvd _)
      subst q
      exact hh (Nat.mul_dvd_mul_left _ (((prime_iff.mp hp).coprime_iff_not_dvd.mpr hj).symm.dvd_of_dvd_mul_left hd'))
    rw [←multiplier_eq ht,←origin_branch_mul,←Nat.add_assoc _ k 1,Nat.pow_succ]
    convert Nat.mul_dvd_mul (h _ ht).2 hw using 1
    ac_rfl

theorem OriginStrip.depth_one (h : OriginStrip D b) (hp : IsPrime p) :
    OriginDepth D b p 1 := by
  simpa only [Nat.mul_one] using h.depth_succ (by decide : 0<1) hp (Or.inl rfl)
    (show OriginDepth D b 1 0 from fun i hi=>by
      rw [Nat.one_mul,Nat.add_zero]
      exact (h.bounds hi).2)

theorem OriginStrip.depth_two (h : OriginStrip D b) (hp : IsPrime p) :
    OriginDepth D b (p*p) 2 :=
  h.depth_succ (Nat.zero_lt_of_lt hp.large) hp (Or.inr rfl) (h.depth_one hp)

end A211384Rounding
#print axioms A211384Rounding.OriginStrip.depth_succ
#print axioms A211384Rounding.OriginStrip.depth_one
#print axioms A211384Rounding.OriginStrip.depth_two
