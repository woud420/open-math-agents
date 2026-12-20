import A211384Track22FiniteGreedyOriginParallelTotal

/-!
# A least subfamily with ratio exceeding its own weight
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l f e : Finset Nat} {D C W : Nat → Nat} {A : Nat → Finset Nat}

def OriginContest (A : Nat → Finset Nat) (D C W : Nat → Nat) (f : Finset Nat) :=
  (∏ i∈f,W i) * (∏ j∈f.biUnion A,C j) < ∏ j∈f.biUnion A,D j

theorem origin_contest_min (h : OriginContest A D C W f) :
    ∃ l⊆f,OriginContest A D C W l ∧
      ∀ e⊆l,e.card<l.card → ¬OriginContest A D C W e := by
  let P := fun n=>∃ l : Finset Nat,l⊆f ∧ l.card=n ∧ OriginContest A D C W l
  obtain ⟨_,⟨l,hl,rfl,he⟩,hu⟩ := least_of_exists (P:=P) ⟨_,f,Finset.Subset.refl _,rfl,h⟩
  exact ⟨l,hl,he,fun e h₁ h₂ hh=>hu _ h₂ ⟨e,Finset.Subset.trans h₁ hl,rfl,hh⟩⟩

theorem OriginContest.member (h : OriginContest A D C W l) : l.Nonempty := by
  by_contra he
  rw [Finset.not_nonempty_iff_eq_empty.mp he] at h
  simp [OriginContest] at h

theorem OriginContest.strict (h : OriginContest A D C W l)
    (he : e⊆l) (hn : ¬OriginContest A D C W e) :
    (∏ i∈l \ e,W i)*(∏ j∈(l.biUnion A) \ e.biUnion A,C j) <
      ∏ j∈(l.biUnion A) \ e.biUnion A,D j := by
  have sub : e.biUnion A⊆l.biUnion A := by
    intro j hj
    obtain ⟨i,hi,hu⟩ := Finset.mem_biUnion.mp hj
    exact Finset.mem_biUnion.mpr ⟨i,he hi,hu⟩
  unfold OriginContest at hn h
  rw [←Finset.prod_sdiff he,←Finset.prod_sdiff (f:=C) sub,
    ←Finset.prod_sdiff (f:=D) sub,Nat.mul_mul_mul_comm] at h
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.le_of_not_lt hn)) h)

theorem OriginContest.private_part (h : OriginContest A D C W l)
    (hi : i∈l) (hn : ¬OriginContest A D C W (l.erase i)) :
    W i*(∏ j∈A i \ (l.erase i).biUnion A,C j) <
      ∏ j∈A i \ (l.erase i).biUnion A,D j := by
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
  rwa [hv,Finset.prod_singleton,hu] at he

end A211384Rounding
#print axioms A211384Rounding.OriginContest.private_part
#print axioms A211384Rounding.OriginContest.strict
