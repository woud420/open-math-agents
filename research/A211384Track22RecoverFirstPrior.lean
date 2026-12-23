import A211384Track22RecoverFirstSelect

/-!
# Every preceding comparison is strict except at the initial equality
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.previous (h : FirstTie n z x y)
    (hb : 1 < b) (hu : 2*b ≤ u) (hv : 3*b ≤ v) (hi : i < n)
    (ht : u*v < (i+1)*b) :
    a u*a v < a i*a b ∨ (i=12 ∧ b=2 ∧ u=4 ∧ v=6 ∧ a i*a b=a u*a v) := by
  rcases lt_or_ge (a u*a v) (a i*a b) with he|he
  · exact .inl he
  have hh : LateTie i b u v := ⟨hb,hu,hv,ht,he⟩
  have hl : i ≤ 12 := le_of_not_gt (fun hl => h.before i b u v hl hi hh)
  exact .inr (hh.initial hl)

theorem FirstTie.prior (h : FirstTie n z x y) : Prior n := by
  by_contra he
  obtain ⟨i,b,u,v,hi,hh⟩ := earliest_tie he
  exact h.before i b u v hh.late hi hh.toLateTie

theorem FirstTie.larger (h : FirstTie n z x y) (hb : z < b)
    (hu : 2*b ≤ u) (hv : 3*b ≤ v) (ht : u*v < (n+1)*b) :
    a u*a v < a n*a b :=
  Nat.lt_of_not_ge (fun he => hb.not_ge (h.last b u v ⟨h.base.trans hb,hu,hv,ht,he⟩))

theorem FirstTie.tight (h : FirstTie n z x y) : n*z ≤ x*y := by
  have hn := h.floor
  have hz := h.base
  by_contra! he
  have hl := (Nat.mul_lt_mul_of_pos_right
    (PowerLoss.strict_index (show n-1 < n by omega)) (positive (show 0 < z by omega))).trans_le
    h.contact
  rcases h.previous hz h.left h.right (by omega : n-1 < n)
    (by rwa [Nat.sub_add_cancel (by omega)]) with hh|hh <;> omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.previous
#print axioms A211384Rounding.LastFall.FirstTie.prior
#print axioms A211384Rounding.LastFall.FirstTie.larger
#print axioms A211384Rounding.LastFall.FirstTie.tight
