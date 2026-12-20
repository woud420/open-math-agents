import A211384Track22FiniteSpanProjectFan

/-!
# Partitioning overlapping binary quotients into disjoint groups
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i z b : Nat} {l : Finset Nat}

def SpanWidth (l : Finset Nat) (k : Nat) :=
  ∀ i∈l, (l.filter (fun j => i≤j ∧ j<2*i)).card≤k

theorem SpanWidth.inherit (h : SpanWidth l k) {m : Finset Nat} (hm : m⊆l) : SpanWidth m k := by
  intro i hi
  have hs : (m.filter (fun j => i≤j ∧ j<2*i)) ⊆ l.filter (fun j => i≤j ∧ j<2*i) :=
    fun j hj => Finset.mem_filter.mpr ⟨hm (Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩
  exact Nat.le_trans (Finset.card_le_card hs) (h _ (hm hi))

theorem SpanWidth.color (h : SpanWidth l k) (hp : ∀ i∈l,0< i) :
    ∃ f : Nat → Nat, (∀ i∈l,f i<k) ∧
      ∀ i∈l, ∀ j∈l, f i=f j → i<j → 2*i≤j := by
  induction l using Finset.strongInductionOn with
  | _ l ih =>
    by_cases he : l.Nonempty
    · let m := l.min' he
      have hm : m∈l := l.min'_mem _
      have ha := hp m hm
      have hs := Finset.erase_subset m l
      obtain ⟨f,hf,hg⟩ := ih (l.erase m) (Finset.erase_ssubset hm) (h.inherit hs)
        (fun _ hi=>hp _ (hs hi))
      let t := l.filter (fun j => m≤j ∧ j<2*m)
      have ht : m∈t := Finset.mem_filter.mpr ⟨hm,by omega⟩
      have hb := Finset.card_erase_add_one ht
      have hd : t.card≤k := h m hm
      have hu : ((t.erase m).image f).card< (Finset.range k).card := by
        rw [Finset.card_range]
        exact Nat.lt_of_le_of_lt Finset.card_image_le (by omega)
      obtain ⟨u,h₁,h₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hu
      have h₃ := Finset.mem_range.mp h₁
      refine ⟨fun i=>if i=m then u else f i,?_,?_⟩
      · intro i hi
        dsimp only
        split
        · exact h₃
        next hne => exact hf _ (Finset.mem_erase.mpr ⟨hne,hi⟩)
      intro i hi j hj h₄ h₅
      have h₆ : m≤ i := Finset.min'_le l _ hi
      have h₇ : j≠m := by omega
      dsimp only at h₄
      rw [if_neg h₇] at h₄
      by_cases hv : i=m
      · subst i
        rw [if_pos rfl] at h₄
        exact Nat.le_of_not_lt fun hi' => h₂ (Finset.mem_image.mpr
          ⟨j,Finset.mem_erase.mpr ⟨h₇,Finset.mem_filter.mpr ⟨hj,h₅.le,hi'⟩⟩,h₄.symm⟩)
      rw [if_neg hv] at h₄
      exact hg _ (Finset.mem_erase.mpr ⟨hv,hi⟩) _ (Finset.mem_erase.mpr ⟨h₇,hj⟩) h₄ h₅
    rw [Finset.not_nonempty_iff_eq_empty.mp he]
    exact ⟨fun _=>0,by simp,by simp⟩

end A211384Rounding
#print axioms A211384Rounding.SpanWidth.inherit
#print axioms A211384Rounding.SpanWidth.color
