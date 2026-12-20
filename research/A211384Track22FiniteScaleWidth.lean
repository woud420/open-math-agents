import A211384Track22FiniteOriginPacket

/-!
# Colouring prime deletions at any scale
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def ScaleWidth (p : Nat) (l : Finset Nat) (k : Nat) :=
  ∀ i∈l, (l.filter (fun j => i≤j ∧ j<p*i)).card≤k

theorem ScaleWidth.inherit (h : ScaleWidth p l k) {m : Finset Nat} (hm : m⊆l) : ScaleWidth p m k := by
  intro i hi
  have hs : (m.filter (fun j => i≤j ∧ j<p*i)) ⊆ l.filter (fun j => i≤j ∧ j<p*i) :=
    fun j hj => Finset.mem_filter.mpr ⟨hm (Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩
  exact Nat.le_trans (Finset.card_le_card hs) (h _ (hm hi))

theorem ScaleWidth.color (h : ScaleWidth p l k) (hu : 1<p) (hp : ∀ i∈l,0< i) :
    ∃ f : Nat → Nat, (∀ i∈l,f i<k) ∧
      ∀ i∈l, ∀ j∈l, f i=f j → i<j → p*i≤j := by
  induction l using Finset.strongInductionOn with
  | _ l ih =>
    by_cases he : l.Nonempty
    · let m := l.min' he
      have hm : m∈l := l.min'_mem _
      have ha := lt_index hu (hp m hm)
      have hs := Finset.erase_subset m l
      obtain ⟨f,hf,hg⟩ := ih (l.erase m) (Finset.erase_ssubset hm) (h.inherit hs)
        (fun _ hi=>hp _ (hs hi))
      let t := l.filter (fun j => m≤j ∧ j<p*m)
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

theorem scale_width_chain (hh : ∀ i∈l,i≥b ∧ p*i≤z)
    (ho : ∀ i∈l, ∀ j∈l, i<j → p*i≤j) (hz : b≤z) :
    (∏ i∈l, Q p i)*a b≤a z := by
  induction l using Finset.strongInductionOn generalizing z with
  | _ l ih =>
    by_cases hl : l.Nonempty
    · let m := l.max' hl
      have hm : m∈l := l.max'_mem _
      obtain ⟨h₁,h₂⟩ := hh m hm
      have h₃ : ∀ i∈l.erase m,i≥b ∧ p*i≤m := by
        intro i hi
        obtain ⟨h₄,h₅⟩ := Finset.mem_erase.mp hi
        have h₆ : i≤m := Finset.le_max' l _ h₅
        exact ⟨(hh _ h₅).1,ho _ h₅ _ hm (by omega)⟩
      have hs := Finset.erase_subset m l
      have h₄ := ih (l.erase m) (Finset.erase_ssubset hm) h₃
        (fun _ hi _ hj => ho _ (hs hi) _ (hs hj)) h₁
      rw [← Finset.mul_prod_erase _ _ hm, Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ h₄) (by rw [quot];exact term_mono h₂)
    rw [Finset.not_nonempty_iff_eq_empty.mp hl,Finset.prod_empty,Nat.one_mul]
    exact term_mono hz

end A211384Rounding
#print axioms A211384Rounding.ScaleWidth.inherit
#print axioms A211384Rounding.ScaleWidth.color
#print axioms A211384Rounding.scale_width_chain
