import A211384Track22FiniteGreedyOriginPanelResult

/-!
# Charging four damped lcm totals with a single shared allowance
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e f : Finset Nat} {D Y C A W : Nat → Nat}

def OriginQuad (D Y C A W : Nat → Nat) (c g : Nat) (l : Finset Nat) :=
  c*(∏ i∈l,W i)*(l.lcm C*l.lcm A) < g*(l.lcm D*l.lcm Y)

def OriginQuadMin (D Y C A W : Nat → Nat) (c g : Nat) (l : Finset Nat) :=
  l.Nonempty ∧ OriginQuad D Y C A W c g l ∧
    ∀ e : Finset Nat,e⊆l → e.Nonempty → e.card<l.card → ¬OriginQuad D Y C A W c g e

theorem origin_quad_min (hf : f.Nonempty) (h : OriginQuad D Y C A W c w f) :
    ∃ l⊆f,OriginQuadMin D Y C A W c w l := by
  let P := fun n=>∃ l : Finset Nat,l⊆f ∧ l.card=n ∧ l.Nonempty ∧ OriginQuad D Y C A W c w l
  obtain ⟨_,⟨l,hl,rfl,he,hh⟩,hu⟩ := least_of_exists (P:=P) ⟨_,f,Finset.Subset.refl _,rfl,hf,h⟩
  exact ⟨l,hl,he,hh,fun e h₁ he h₂ hh=>hu _ h₂ ⟨e,Finset.Subset.trans h₁ hl,rfl,he,hh⟩⟩



theorem OriginQuadMin.width (h : OriginQuadMin D Y C A W c w l)
    (hh : ∀ i∈l,w*(D i*Y i)≤c*W i*(C i*A i)) : 2≤l.card := by
  by_contra! he
  have := Finset.card_pos.mpr h.1
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show l.card=1 by omega)
  have hv := h.2.1
  simp [OriginQuad] at hv
  exact Nat.not_lt_of_ge (hh _ (Finset.mem_singleton_self _)) hv

theorem OriginQuadMin.part (h : OriginQuadMin D Y C A W c w l) (he : e⊆l) (he' : e.Nonempty)
    (hf : (l \ e).Nonempty) (hd : 0<l.lcm D) (hy : 0<l.lcm Y) (hc : 0<l.lcm C) (ha : 0<l.lcm A) :
    (∏ i∈l \ e,W i)*(originPart C l e*originPart A l e) < originPart D l e*originPart Y l e := by
  have h₁ := (Finset.ssubset_iff_of_subset he).mpr (by
    obtain ⟨i,hi⟩ := hf;exact ⟨i,Finset.mem_sdiff.mp hi⟩)
  have hv := Nat.le_of_not_lt (h.2.2 _ he he' (Finset.card_lt_card h₁))
  have hh := h.2.1
  unfold OriginQuad at hh
  rw [←Finset.prod_sdiff he,←origin_bloc_increment he hd,←origin_bloc_increment he hy,
    ←origin_bloc_increment he hc,←origin_bloc_increment he ha] at hh
  apply Nat.lt_of_mul_lt_mul_right (a:=w*(e.lcm D*e.lcm Y))
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ hv)
  unfold originPart
  convert hh using 1 <;> ac_rfl
theorem OriginQuadMin.row (h : OriginQuadMin D Y C A W c w l) (hi : i∈l) (hl : 2≤l.card)
    (hd : 0<l.lcm D) (hy : 0<l.lcm Y) (hc : 0<l.lcm C) (ha : 0<l.lcm A) :
    W i*(originDelta C l i*originDelta A l i) < originDelta D l i * originDelta Y l i := by
  have he : (l.erase i).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_erase_add_one hi;omega)
  have ht : l \ l.erase i = {i} := by
    ext j
    by_cases hh : j=i
    · subst j;simp [hi]
    simp [hh]
  have hf : (l \ l.erase i).Nonempty := ht.symm ▸ Finset.singleton_nonempty i
  have hv := h.part (Finset.erase_subset ..) he hf hd hy hc ha
  simpa [originPart,ht,originDelta] using hv

end A211384Rounding
#print axioms A211384Rounding.OriginQuadMin.width
#print axioms A211384Rounding.OriginQuadMin.row
