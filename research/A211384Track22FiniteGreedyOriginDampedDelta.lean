import A211384Track22FiniteGreedyOriginDampedMove

/-!
# Every partition forces a lifted valuation to increase on at least one side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e : Finset Nat} {D C W : Nat → Nat}

theorem origin_bloc_taller (hd : 0<l.lcm D) (hc : 0<l.lcm C)
    (he : e⊆l) (hi : i∈l \ e) (hj : j∈e) (ht : IsPrime t) (hn : 0<n)
    (hh : t^n∣residual (Nat.gcd (C i) (C j)) (Nat.gcd ((l \ e).lcm D) (e.lcm D))) :
    (D i).factorization t<(C i).factorization t ∨
    (D j).factorization t<(C j).factorization t := by
  have h₁ := Nat.pos_of_dvd_of_pos (Finset.dvd_lcm (Finset.sdiff_subset hi)) hc
  have h₂ := Nat.pos_of_dvd_of_pos (Finset.dvd_lcm (he hj)) hc
  have h₃ : 0<(l \ e).lcm D := Nat.pos_of_dvd_of_pos (Finset.lcm_dvd
    (fun _ h=>Finset.dvd_lcm (Finset.sdiff_subset h))) hd
  have h₄ : 0<e.lcm D := Nat.pos_of_dvd_of_pos (Finset.lcm_dvd
    (fun _ h=>Finset.dvd_lcm (he h))) hd
  have h₅ := joint_value_dvd (Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hi) h₃) h₃ (Finset.dvd_lcm hi) t
  have h₆ := joint_value_dvd (Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hj) h₄) h₄ (Finset.dvd_lcm hj) t
  have hg := Nat.gcd_pos_of_pos_left (C j) h₁
  have hv := ((prime_iff.mp ht).pow_dvd_iff_le_factorization
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) hg).ne').mp hh
  rw [joint_value_residual hg (Nat.gcd_pos_of_pos_left _ h₃),
    Nat.factorization_gcd h₁.ne' h₂.ne',Finsupp.inf_apply,
    Nat.factorization_gcd h₃.ne' h₄.ne',Finsupp.inf_apply] at hv
  omega

theorem origin_bloc_weak (hd : 0<l.lcm D) (hc : 0<l.lcm C)
    (h : OriginBloc D C W w l) (hv : ∀ i∈l,w≤W i) (hw : 0<w) (hl : l.Nonempty) :
    ∃ i∈l,∃ t,IsPrime t ∧ t∣D i := by
  obtain ⟨i,hi⟩ := hl
  have h₁ : 0<∏ j∈l.erase i,W j := Finset.prod_pos fun _ hj=>
    lt_of_lt_of_le hw (hv _ (Finset.mem_erase.mp hj).2)
  have h₂ := Nat.le_mul_of_pos_left (W i) h₁
  rw [Finset.prod_erase_mul _ W hi] at h₂
  have h₃ := lt_of_le_of_lt (le_trans (le_trans (hv _ hi) h₂)
    (Nat.le_mul_of_pos_right _ hc)) h
  have h₄ := (Nat.lt_mul_iff_one_lt_right hw).mp h₃
  obtain ⟨t,ht⟩ := Nat.nonempty_primeFactors.mpr h₄
  obtain ⟨ht,hh,_⟩ := Nat.mem_primeFactors.mp ht
  obtain ⟨j,hj,hdj⟩ := origin_bloc_choose hd (prime_iff.mpr ht)
    (by decide : 0<1) (by rwa [pow_one])
  rw [pow_one] at hdj
  exact ⟨j,hj,t,prime_iff.mpr ht,hdj⟩

end A211384Rounding
#print axioms A211384Rounding.origin_bloc_taller
#print axioms A211384Rounding.origin_bloc_weak
