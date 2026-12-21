import A211384Track22FiniteGreedyOriginBranchTolls

/-!
# Every admissible suppression still requires at least two charged deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D : Nat→Nat}

def OriginBranchWitness (D : Nat→Nat) (p z d k : Nat) (l : Finset Nat) (i : Nat) :=
  originWeight z d k i < originBranchCost D p z l i ∨
    ∃ u∈originTipping p l i,
      D (p*(p*u)) < D (p*u) ∨
        (OriginCutHere p z l i ∧ D u < D (p*u) ∧
          D (p*(p*u))*D u < D (p*u)^2)

theorem OriginBranchSet.step (h : OriginBranchSet D b p p z d k l) (hs : OriginStrip D b) (hp : IsPrime p)
    (hz : 0<z) (hi : i∈l) : OriginBranchWitness D p z d k l i := by
  unfold OriginBranchWitness
  by_cases he : originWeight z d k i < originBranchCost D p z l i
  · exact Or.inl he
  right
  by_contra! hh
  by_cases hx : OriginCutHere p z l i
  · apply Nat.not_lt_of_ge _ (h.curve hs hp hz hi hx)
    apply Nat.mul_le_mul (Nat.le_of_not_lt he)
    apply Finset.prod_le_prod (fun _ _=>Nat.zero_le _)
    intro u hu
    have h₁ := hh u hu
    by_cases hv : D u<D (p*u)
    · exact h₁.2 hx hv
    rw [pow_two]
    exact Nat.mul_le_mul h₁.1 (Nat.le_of_not_lt hv)
  apply Nat.not_lt_of_ge _ (h.fall hs hp hz hi hx)
  exact Nat.mul_le_mul (Nat.le_of_not_lt he)
    (Finset.prod_le_prod (fun _ _=>Nat.zero_le _) (fun _ hu=>(hh _ hu).1))

def OriginBranchTrace (D : Nat→Nat) (p z d k : Nat) (l : Finset Nat) :=
  l⊆primeRows z ∧ 2≤l.card ∧
    ((∏ i∈l,originBranchCost D p z l i) ∣ originAllBranchTolls D (p*p*z)^2) ∧
    (∀ i∈l,OriginBranchWitness D p z d k l i) ∧
    (∀ i∈l,∀ j∈l,i≠j → ∀ u∈originTipping p l i,∀ v∈originTipping p l j,¬u∣v)

theorem Peak.origin_branch_descent (h : Peak p p z) (hz : 27≤z) (hn : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : OriginStrip D b)
    (hb : 0<b) (hd : 0<d)
    (hw : d^(primeRows z).card*z^k*originBranchFee b p p z≤d*slots p p z)
    (he : ∀ l,¬OriginBranchTrace D p z d k l) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  have hz' := Nat.zero_lt_of_lt h.base
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨l,hl⟩ := h.origin_branch_choose hz hn hs hf hh hb hd hw
  exact he l ⟨hl.1,hl.2.1,origin_branch_total_cost (Nat.zero_lt_of_lt h.pair.left.large) hz' hl.1,
    fun _ hi=>hl.step hh h.pair.left hz' hi,fun _ hi _ hj hn _ hu _ hv=>
      origin_till_exclusive hz' hl.1 hi hj hn hu hv⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_branch_descent
#print axioms A211384Rounding.OriginBranchSet.step
