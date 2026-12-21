import A211384Track22FiniteGreedyOriginTollTotal

/-!
# Without an overlap cap each of two rows must pay by a local collision or an exceptional greedy step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def OriginTollWitness (p z d k : Nat) (l : Finset Nat) (i : Nat) :=
  originWeight z d k i < originTillCost p z l i ∨
    ∃ u∈originTipping p l i,
      multiplier (p*(p*u)) < multiplier (p*u) ∨
        (OriginCutHere p z l i ∧ multiplier u < multiplier (p*u) ∧
          multiplier (p*(p*u))*multiplier u < multiplier (p*u)^2)

theorem OriginTillSet.step (h : OriginTillSet p p z d k l) (hp : IsPrime p)
    (hz : 0<z) (hi : i∈l) : OriginTollWitness p z d k l i := by
  unfold OriginTollWitness
  by_cases he : originWeight z d k i < originTillCost p z l i
  · exact Or.inl he
  right
  by_contra! hh
  by_cases hx : OriginCutHere p z l i
  · apply Nat.not_lt_of_ge _ (h.curve hp hz hi hx)
    apply Nat.mul_le_mul (Nat.le_of_not_lt he)
    apply Finset.prod_le_prod (fun _ _=>Nat.zero_le _)
    intro u hu
    have h₁ := hh u hu
    by_cases hv : multiplier u<multiplier (p*u)
    · exact h₁.2 hx hv
    rw [pow_two]
    exact Nat.mul_le_mul h₁.1 (Nat.le_of_not_lt hv)
  apply Nat.not_lt_of_ge _ (h.fall hp hz hi hx)
  exact Nat.mul_le_mul (Nat.le_of_not_lt he)
    (Finset.prod_le_prod (fun _ _=>Nat.zero_le _) (fun _ hu=>(hh _ hu).1))

def OriginTollTrace (p z d k : Nat) (l : Finset Nat) :=
  l⊆primeRows z ∧ 2≤l.card ∧
    ((∏ i∈l,originTillCost p z l i) ∣ originAllTolls (p*p*z)^2) ∧
    (∀ i∈l,OriginTollWitness p z d k l i) ∧
    (∀ i∈l,∀ j∈l,i≠j → ∀ u∈originTipping p l i,∀ v∈originTipping p l j,¬u∣v)

theorem Peak.origin_toll_descent (h : Peak p p z) (hz : 27≤z) (hn : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hd : 0<d)
    (hw : d^(primeRows z).card*z^k≤d*slots p p z)
    (he : ∀ l,¬OriginTollTrace p z d k l) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  have hz' := Nat.zero_lt_of_lt h.base
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨l,hl⟩ := h.origin_till_quad hz hn hs hf hd hw
  exact he l ⟨hl.1,hl.2.1,origin_till_total_cost (Nat.zero_lt_of_lt h.pair.left.large) hz' hl.1,
    fun _ hi=>hl.step h.pair.left hz' hi,fun _ hi _ hj hn _ hu _ hv=>
      origin_till_exclusive hz' hl.1 hi hj hn hu hv⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_toll_descent
#print axioms A211384Rounding.OriginTillSet.step
