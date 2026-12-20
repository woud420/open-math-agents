import A211384Track22FiniteJointLossCutToggle

/-!
# A directed cut capturing a quarter of the logarithm of a least common multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open scoped symmDiff

variable {l : Finset Nat} {f : Finset Nat → Nat}

theorem joint_toggle_four (hi : i∈l) (hj : j∈l) (hn : i≠j)
    (hf : ∀ e⊆l, i∈e → j∉e → x∣f e) :
    x^l.powerset.card∣(∏ e∈l.powerset, f e)^4 := by
  have ht := Finset.prod_dvd_prod_of_dvd (fun _=>x) _ fun e he=>
    joint_toggle_double hi hj hn hf (Finset.mem_powerset.mp he)
  rw [Finset.prod_const,Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    joint_toggle_prod hi f,joint_toggle_prod hi (fun e=>f (e ∆ {j})),
    joint_toggle_prod hj f] at ht
  rwa [show (∏ e∈l.powerset, f e)^4=(∏ e∈l.powerset, f e)*(∏ e∈l.powerset, f e)*
      ((∏ e∈l.powerset, f e)*(∏ e∈l.powerset, f e)) by ring]

theorem joint_quarter_cut (hx : 0<x) (hp : ∀ e⊆l,0<f e)
    (h : ∀ t∈x.primeFactors, ∃ i∈l,∃ j∈l,i≠j ∧ ∀ e⊆l, i∈e → j∉e →
      t^(x.factorization t)∣f e) :
    ∃ e⊆l,x≤f e^4 := by
  have he : l.powerset.Nonempty := ⟨l,Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  have hh := Finset.card_pos.mpr he
  obtain ⟨e,he',hmax⟩ := Finset.exists_max_image l.powerset f he
  let y := ∏ e∈l.powerset, f e
  have hy : 0<y := Finset.prod_pos (fun _ he=>hp _ (Finset.mem_powerset.mp he))
  have hd : x^l.powerset.card∣y^4 := by
    apply (Nat.factorization_le_iff_dvd (Nat.pow_pos hx).ne' (Nat.pow_pos hy).ne').mp
    intro t
    by_cases ht : t∈x.primeFactors
    · obtain ⟨i,hi,j,hj,hn,hf⟩ := h t ht
      have h₁ := joint_toggle_four hi hj hn hf
      rw [←Nat.pow_mul,Nat.mul_comm] at h₁
      rw [joint_value_pow]
      exact ((Nat.mem_primeFactors.mp ht).1.pow_dvd_iff_le_factorization
        (Nat.pow_pos hy).ne').mp h₁
    have h₁ : x.factorization t=0 := by
      rw [←Nat.primeFactorsList_count_eq]
      exact List.count_eq_zero_of_not_mem (fun h=>ht (List.mem_toFinset.mpr h))
    rw [joint_value_pow,h₁,Nat.mul_zero]
    exact Nat.zero_le _
  refine ⟨e,Finset.mem_powerset.mp he',?_⟩
  have hv := Finset.prod_le_prod' hmax
  rw [Finset.prod_const] at hv
  apply (Nat.pow_le_pow_iff_left hh.ne').mp
  rw [←Nat.pow_mul,Nat.mul_comm 4,Nat.pow_mul]
  exact le_trans (Nat.le_of_dvd (Nat.pow_pos hy) hd) (Nat.pow_le_pow_left hv _)

end A211384Rounding
#print axioms A211384Rounding.joint_toggle_four
#print axioms A211384Rounding.joint_quarter_cut
