import A211384Track22FiniteGreedyOriginBloc

/-!
# Every residual contribution in a minimal family beats its full weight
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e : Finset Nat} {D C W : Nat → Nat}

theorem origin_bloc_increment (he : e⊆l) (hd : 0<l.lcm D) :
    residual ((l \ e).lcm D) (e.lcm D)*e.lcm D=l.lcm D := by
  rw [rise_residual_lcm (Nat.pos_of_dvd_of_pos (Finset.lcm_dvd
    (fun _ h=>Finset.dvd_lcm (Finset.sdiff_subset h))) hd)]
  change lcm ((l \ e).lcm D) (e.lcm D) = l.lcm D
  rw [←Finset.lcm_union,Finset.sdiff_union_of_subset he]

theorem OriginLeast.private_part (h : OriginLeast D C W w l) (he : e⊆l) (he' : e.Nonempty)
    (hf : (l \ e).Nonempty) (hd : 0<l.lcm D) (hc : 0<l.lcm C) :
    (∏ i∈l \ e,W i)*residual ((l \ e).lcm C) (e.lcm C) <
      residual ((l \ e).lcm D) (e.lcm D) := by
  have h₁ := (Finset.ssubset_iff_of_subset he).mpr (by
    obtain ⟨i,hi⟩ := hf;exact ⟨i,Finset.mem_sdiff.mp hi⟩)
  have hv := Nat.le_of_not_lt (h.2.2 _ he he' (Finset.card_lt_card h₁))
  have hh := h.2.1
  unfold OriginBloc at hh
  rw [←Finset.prod_sdiff he,←origin_bloc_increment he hd,
    ←origin_bloc_increment he hc,Nat.mul_mul_mul_comm,Nat.mul_left_comm w] at hh
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.mul_le_mul_left _ hv) hh)

theorem OriginLeast.row (h : OriginLeast D C W w l) (hi : i∈l) (hl : 2≤l.card)
    (hd : 0<l.lcm D) (hc : 0<l.lcm C) :
    W i*residual (C i) ((l.erase i).lcm C) < residual (D i) ((l.erase i).lcm D) ∧
    w*Nat.gcd (D i) ((l.erase i).lcm D)<Nat.gcd (C i) ((l.erase i).lcm C) := by
  have he : (l.erase i).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_erase_add_one hi;omega)
  have ht : l \ l.erase i = {i} := by
    ext j
    by_cases hh : j=i
    · subst j;simp [hi]
    simp [hh]
  have hf : (l \ l.erase i).Nonempty := ht.symm ▸ Finset.singleton_nonempty i
  have hv := h.private_part (Finset.erase_subset ..) he hf hd hc
  have hu := h.split (Finset.erase_subset ..) he hf hd
  simpa [ht] using And.intro hv hu

end A211384Rounding
#print axioms A211384Rounding.OriginLeast.private_part
#print axioms A211384Rounding.OriginLeast.row
