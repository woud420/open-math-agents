import A211384Track22FiniteGreedyOriginAssignTail

/-!
# Removing the product over all lower overlaps for repeated sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem OriginAssigned.trace (h : OriginAssigned p z d k l)
    (hp : IsPrime p) (hz : 0<z) (hd : 0<d) : OriginRawTrace p z 0 d k l := by
  have hv : OriginPrivateLoss p z 0 d k l := by
    intro i hi
    apply lt_of_lt_of_le (h.2.2 i hi).1
    apply Finset.prod_le_prod (fun _ _=>Nat.zero_le _)
    intro u hu
    exact Nat.le_of_dvd (origin_raw_pos ..)
      (origin_account_raw hp hz (origin_active_child hp hz (h.1 hi) (Finset.mem_sdiff.mp hu).1))
  exact hv.trace hp hz hd h.1 h.2.1

theorem OriginAssigned.reverse (h : OriginAssigned p z d k l)
    (hp : IsPrime p) (hz : 1<z) (ha : a z=modulus z) (hb : a (p*z)=modulus (p*z))
    (hd : 0<d) (he : originDebtQ p z≤d) : OriginReverse p z 0 1 k l := by
  have hz' := Nat.zero_lt_of_lt hz
  have h₁ : OriginSharedGain p z 0 1 k l := by
    intro i hi
    have hv := origin_account_limit hp hz ha hb (show originOverlap (originRows p) l i⊆originAssignSet p z
      from fun _ hu=>origin_active_child hp hz' (h.1 hi) (Finset.mem_inter.mp hu).1)
    apply lt_of_le_of_lt _ (h.2.2 i hi).2
    apply le_trans (Nat.mul_le_mul_left _ hv)
    rw [originWeight,originWeight,Nat.one_mul,←Nat.mul_assoc,Nat.mul_comm _ (originDebtQ ..)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)
  have h₂ := h.trace hp hz' hd
  refine ⟨⟨h.1,h.2.1,?_,h₂.2.2.2⟩,h₁,fun _ hi=>h₁.rise hp hz' (by decide) h.1 hi⟩
  intro i hi
  obtain ⟨u,hu,hv⟩ := h₂.2.2.1 i hi
  exact ⟨u,hu,lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)) hv⟩

theorem Peak.origin_assign_descent (h : Peak p p z) (hz : 27≤z) (hn : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hd : 0<d)
    (hw : d^(primeRows z).card*z^k*originDebtQ p (p*z)≤slots p p z)
    (he : ∀ l,¬(OriginRawTrace p z 0 d k l ∧
      (originDebtQ p z≤d → OriginReverse p z 0 1 k l))) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨ha,hb,_⟩ := h.step_resets (by omega) (by omega) hs hf
  obtain ⟨l,hl⟩ := h.origin_assigned hn ha hb hd hw
  exact he l ⟨hl.trace h.pair.left (Nat.zero_lt_of_lt h.base) hd,hl.reverse h.pair.left h.base ha hb hd⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_assign_descent
#print axioms A211384Rounding.OriginAssigned.reverse
