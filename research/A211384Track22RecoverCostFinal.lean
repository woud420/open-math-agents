import A211384Track22RecoverCostBig

/-!
# A required return from a triple product on an explicit interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.cost_final (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6630 ≤ z) (hu : 2*z ≤ q) (hd : Q 2 (3*q) < Q 2 z)
    (hb : b=(2*z+2)/3) (hc : z ≤ 174756 ∨ 9*(2*b-z)+5 ≤ Q 2 b) :
    ∃ i, z < i ∧ i ≤ 2*b ∧ ShiftTriple i ∧ Q 2 i < Q 2 (i-1) ∧
      a (2*b) ≤ 18*a i ∧ 4*a b < a i-a (i-1) ∧ 7281*Q 2 i < Q 2 z ∧
      ∀ v, 3*z ≤ v → v < 3*q → Q 2 z < Q 2 v ∧
        (¬Earlier n → Q 2 z < bothBounds n 2 i (Q 2 i) (v-i)) := by
  have hn := h.binary.1
  have hr := double_record
  have hh := h.lower (by decide : 2 ≤ 2) (by decide : 2 < 1473) (by omega : 3*1473 ≤ b) (by omega)
  obtain ⟨i,hx,hy,hf,ha,hj,hs⟩ := h.cost_big hp hz hu hd (by omega : (2*z+2)/3 ≤ b)
    (by omega) (by omega)
  have hg := (h.fast_core hp hz hu hd hb (le_refl _) (by omega)).1
  refine ⟨i,hx,hy,hs,hf,ha,hj,h.rest_low hp hz hu hd hg (by omega) hy ha,?_⟩
  intro v hv hw
  have ht : 3*i ≤ 3*q := by omega
  exact ⟨(h.binary_band hx ht hv hw).2.2,fun he => (h.all_returns hx ht hv hw he).2.1⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.cost_final
