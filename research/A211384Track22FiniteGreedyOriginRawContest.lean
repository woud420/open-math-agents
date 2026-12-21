import A211384Track22FiniteGreedyOriginRawPrice

/-!
# A minimum over all nonempty unions with a single global tax
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l f e : Finset Nat} {D C W : Nat → Nat} {A : Nat → Finset Nat}

def OriginRawContest (A : Nat → Finset Nat) (D C W : Nat → Nat) (b : Nat) (f : Finset Nat) :=
  b*(∏ i∈f,W i)*(∏ j∈f.biUnion A,C j) < ∏ j∈f.biUnion A,D j

theorem origin_raw_contest_min (h : OriginRawContest A D C W b f) :
    ∃ l⊆f,OriginRawContest A D C W b l ∧
      ∀ e⊆l,e.card<l.card → ¬OriginRawContest A D C W b e := by
  let P := fun n=>∃ l : Finset Nat,l⊆f ∧ l.card=n ∧ OriginRawContest A D C W b l
  obtain ⟨_,⟨l,hl,rfl,he⟩,hu⟩ := least_of_exists (P:=P) ⟨_,f,Finset.Subset.refl _,rfl,h⟩
  exact ⟨l,hl,he,fun e h₁ h₂ hh=>hu _ h₂ ⟨e,Finset.Subset.trans h₁ hl,rfl,hh⟩⟩

theorem OriginRawContest.member (h : OriginRawContest A D C W b l) (hb : 0<b) : l.Nonempty := by
  by_contra he
  rw [Finset.not_nonempty_iff_eq_empty.mp he] at h
  simp [OriginRawContest] at h
  omega

theorem OriginRawContest.strict (h : OriginRawContest A D C W b l)
    (he : e⊆l) (hn : ¬OriginRawContest A D C W b e) :
    (∏ i∈l \ e,W i)*(∏ j∈(l.biUnion A) \ e.biUnion A,C j) <
      ∏ j∈(l.biUnion A) \ e.biUnion A,D j := by
  have sub : e.biUnion A⊆l.biUnion A := by
    intro j hj
    obtain ⟨i,hi,hu⟩ := Finset.mem_biUnion.mp hj
    exact Finset.mem_biUnion.mpr ⟨i,he hi,hu⟩
  unfold OriginRawContest at hn h
  rw [←Finset.prod_sdiff he,←Finset.prod_sdiff (f:=C) sub,
    ←Finset.prod_sdiff (f:=D) sub,Nat.mul_left_comm b,
    Nat.mul_mul_mul_comm] at h
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.le_of_not_lt hn)) h)

theorem OriginRawContest.private_part (h : OriginRawContest A D C W b l)
    (hi : i∈l) (hn : ¬OriginRawContest A D C W b (l.erase i)) :
    W i*(∏ j∈originPrivate A l i,C j) < ∏ j∈originPrivate A l i,D j := by
  have he := h.strict (Finset.erase_subset ..) hn
  have hv : l \ l.erase i = {i} := by
    ext j
    by_cases hh : j=i
    · subst j;simp [hi]
    simp [hh]
  have hu : l.biUnion A \ (l.erase i).biUnion A = A i \ (l.erase i).biUnion A := by
    conv => lhs;arg 1;rw [←Finset.insert_erase hi,Finset.biUnion_insert]
    ext j
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  rw [hv,Finset.prod_singleton,hu] at he
  exact he

end A211384Rounding
#print axioms A211384Rounding.OriginRawContest.private_part
