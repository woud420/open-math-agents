import A211384Track22RecoverCostReturn

/-!
# A third factor is required throughout a concrete interval of base indices
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.cost_range (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6630 ≤ z) (hu : 2*z ≤ q) (hd : Q 2 (3*q) < Q 2 z)
    (he : ¬ Earlier n) (hl : z ≤ 65532) :
    TripleReturn n z q ((2*z+2)/3) := by
  by_contra hc
  have := (h.cost_early hp hz hu hd (le_refl _) (by omega) he hc).1
  omega

theorem FirstTie.cost_descent (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6630 ≤ z) (hu : 2*z ≤ q) (hd : Q 2 (3*q) < Q 2 z)
    (ht : (2*z+2)/3 ≤ b) (hl : 4*b ≤ 3*z)
    (hw : 24*(2*b-z) ≤ Q 2 b ∨
      2*(b*(24*(2*b-z))^(3*Nat.log 2 b)) ≤ a z ∨ 24*(2*b-z) ≤ 524288)
    (hc : ∀ i, ShortJump z (2*b) i → ShiftTriple i → ∃ v, 3*z ≤ v ∧ v < 3*q ∧
       bothBounds n 2 i (Q 2 i) (v-i) ≤ Q 2 z) :
    Earlier n := by
  by_contra he
  have hh : ¬ TripleReturn n z q b := by
    rintro ⟨i,hi,hs,hv⟩
    obtain ⟨v,hv₁,hv₂,hv₃⟩ := hc i hi hs
    exact (hv v hv₁ hv₂).2.not_ge hv₃
  have := h.cost_return hp hz hu hd ht hl he hh
  have := h.cost_early hp hz hu hd ht hl he hh
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.cost_range
#print axioms A211384Rounding.LastFall.FirstTie.cost_descent
