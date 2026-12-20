import A211384Track22FiniteTieBoostPair

/-!
# Telescoping the two growth intervals without overlapping endpoints
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_even_disjoint (S : Finset Nat) (h : ∀ i∈S, 4≤ i ∧ i≤u ∧ 2∣i)
    (hu : 1≤u) :
    (∏ i∈S, a (q*i))*a q ≤ (∏ i∈S, a (q*(i-2)))*a (q*u) := by
  induction S using Finset.strongInductionOn generalizing u with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|he
    · subst S
      simpa using term_mono (Nat.le_mul_of_pos_right q hu)
    let i := S.max' he
    have hi : i∈S := S.max'_mem _
    obtain ⟨ha,hb,hc⟩ := h i hi
    have hl : ∀ j∈S.erase i, 4≤j ∧ j≤ i-2 ∧ 2∣j := by
      intro j hj
      obtain ⟨hn,hj⟩ := Finset.mem_erase.mp hj
      obtain ⟨hl,_,ho⟩ := h j hj
      have : j≤ i := S.le_max' j hj
      exact ⟨hl,by omega,ho⟩
    have hv := ih (S.erase i) (Finset.erase_ssubset hi) hl (by omega)
    rw [←Finset.mul_prod_erase _ _ hi,←Finset.mul_prod_erase _ (fun i=>a (q*(i-2))) hi,
      Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ hv) ?_
    rw [Nat.mul_comm _ (a (q*(i-2))),Nat.mul_comm (a (q*i))]
    exact Nat.mul_le_mul_left _ (term_mono (Nat.mul_le_mul_left q hb))

theorem tie_double_disjoint (S : Finset Nat) (h : ∀ i∈S, 4≤ i ∧ 2*i+2≤z ∧ 4∣i)
    (hz : 1≤z) :
    (∏ i∈S, a (q*i)*a (q*(2*i+2)))*a q ≤
      (∏ i∈S, a (q*(i-1))*a (q*(2*i)))*a (q*z) := by
  let f : Nat → Nat := fun i=>2*i+2
  have hh : Disjoint S (S.image f) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hj
    have := h _ hi
    have := h _ hj
    unfold f at he
    omega
  have ht : ∀ i∈S∪S.image f, 4≤ i ∧ i≤z ∧ 2∣i := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · have := h _ hi; omega
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hi
    have := h _ hj
    unfold f at he
    omega
  have hu := tie_even_disjoint (q:=q) _ ht hz
  have hi : Set.InjOn f S := by
    intro i _ j _ he
    unfold f at he
    omega
  rw [Finset.prod_union hh,Finset.prod_union hh,Finset.prod_image hi,Finset.prod_image hi,
    ←Finset.prod_mul_distrib,←Finset.prod_mul_distrib] at hu
  refine Nat.le_trans hu (Nat.mul_le_mul_right _ (Finset.prod_le_prod' fun i _=>?_))
  unfold f
  rw [Nat.add_sub_cancel]
  exact Nat.mul_le_mul_right _ (term_mono (Nat.mul_le_mul_left _ (by omega)))

end A211384Rounding
#print axioms A211384Rounding.tie_even_disjoint
#print axioms A211384Rounding.tie_double_disjoint
