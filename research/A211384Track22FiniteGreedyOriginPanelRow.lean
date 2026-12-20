import A211384Track22FiniteGreedyOriginPanel

/-!
# Both lower private factors pay jointly for the upper private factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e : Finset Nat} {D Y C W : Nat → Nat}

def originPart (D : Nat → Nat) (l e : Finset Nat) :=
  residual ((l \ e).lcm D) (e.lcm D)

theorem OriginPanelMin.part (h : OriginPanelMin D Y C W w l) (he : e⊆l) (he' : e.Nonempty)
    (hf : (l \ e).Nonempty) (hd : 0<l.lcm D) (hy : 0<l.lcm Y) (hc : 0<l.lcm C) :
    (∏ i∈l \ e,W i)*originPart C l e < originPart D l e * originPart Y l e := by
  have h₁ := (Finset.ssubset_iff_of_subset he).mpr (by
    obtain ⟨i,hi⟩ := hf;exact ⟨i,Finset.mem_sdiff.mp hi⟩)
  have hv := Nat.le_of_not_lt (h.2.2 _ he he' (Finset.card_lt_card h₁))
  have hh := h.2.1
  unfold OriginPanel at hh
  rw [←Finset.prod_sdiff he,←origin_bloc_increment he hd,←origin_bloc_increment he hy,
    ←origin_bloc_increment he hc,Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm
      (residual ((l \ e).lcm D) _),Nat.mul_left_comm w] at hh
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.mul_le_mul_left _ hv) hh)

theorem OriginPanelMin.row (h : OriginPanelMin D Y C W w l) (hi : i∈l) (hl : 2≤l.card)
    (hd : 0<l.lcm D) (hy : 0<l.lcm Y) (hc : 0<l.lcm C) :
    W i*originDelta C l i < originDelta D l i * originDelta Y l i := by
  have he : (l.erase i).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_erase_add_one hi;omega)
  have ht : l \ l.erase i = {i} := by
    ext j
    by_cases hh : j=i
    · subst j;simp [hi]
    simp [hh]
  have hf : (l \ l.erase i).Nonempty := ht.symm ▸ Finset.singleton_nonempty i
  have hv := h.part (Finset.erase_subset ..) he hf hd hy hc
  simpa [originPart,ht,originDelta] using hv

theorem OriginPanelMin.width (h : OriginPanelMin D Y C W w l)
    (hh : ∀ i∈l,w*(D i*Y i)≤W i*C i) : 2≤l.card := by
  by_contra! he
  have := Finset.card_pos.mpr h.1
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show l.card=1 by omega)
  have hv := h.2.1
  simp [OriginPanel] at hv
  exact Nat.not_lt_of_ge (hh _ (Finset.mem_singleton_self _)) hv

end A211384Rounding
#print axioms A211384Rounding.OriginPanelMin.row
#print axioms A211384Rounding.OriginPanelMin.width
