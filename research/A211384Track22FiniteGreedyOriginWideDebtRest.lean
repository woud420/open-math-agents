import A211384Track22FiniteGreedyOriginWideDebt

/-!
# The complement of a maximal chain contributes to the discrepancy
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {U S T : Finset Nat}

theorem origin_line_complement (hn : 0<n) (t : Nat) :
    ∃ S : Finset Nat,S⊆n.properDivisors ∧ OriginLine S ∧
      (∑ d∈n.properDivisors \ S,(multiplier d).factorization t)≤(originDebt n).factorization t := by
  obtain ⟨S,hS,hL,h₁⟩ := origin_line_branch hn t
  refine ⟨S,hS,hL,?_⟩
  have hp : ∀ d∈n.properDivisors,0<multiplier d :=
    fun _ hd=>mul_pos_of_step (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 hn)
  have h₂ := origin_value_mul (origin_debt_pos hn) (modulus_pos n) t
  rw [origin_debt_trunk hn,originMultTrunk,Nat.factorization_prod (fun d hd=>(hp _ hd).ne'),
    Finsupp.finsetSum_apply,←Finset.sum_sdiff hS] at h₂
  omega

theorem origin_line_inter (hL : OriginLine S)
    (he : ∀ d∈T,∀ e∈T,d∣e → d=e) :
    (S∩T).card≤1 := by
  apply Finset.card_le_one.mpr
  intro d hd e he'
  obtain ⟨hd,ht⟩ := Finset.mem_inter.mp hd
  obtain ⟨he',hu⟩ := Finset.mem_inter.mp he'
  rcases hL _ hd _ he' with h|h
  · exact he _ ht _ hu h
  exact (he _ hu _ ht h).symm

theorem origin_line_erase (hL : OriginLine S) (hn : 0<n) (ht : Nat.Prime t)
    (hw : 0<w) (hd : t^w∣originManyShare n k) :
    k≤((n.properDivisors \ S).filter
      (fun d=>w≤(multiplier d).factorization t)).card := by
  obtain ⟨T,hT,h₁,h₂⟩ := (origin_many_power_iff hn ht hw).mp hd
  have h₃ := origin_line_inter hL h₂
  have h₄ : k≤(T \ S).card := by rw [Finset.card_sdiff];omega
  apply le_trans h₄
  apply Finset.card_le_card
  intro d he
  obtain ⟨he,hs⟩ := Finset.mem_sdiff.mp he
  obtain ⟨hu,hv,hx,hy⟩ := h₁ _ he
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Nat.mem_properDivisors.mpr ⟨hx,hv⟩,hs⟩,
    (ht.pow_dvd_iff_le_factorization (mul_pos_of_step hu).ne').mp hy⟩

end A211384Rounding
#print axioms A211384Rounding.origin_line_complement
#print axioms A211384Rounding.origin_line_inter
#print axioms A211384Rounding.origin_line_erase
