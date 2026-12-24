import A211384Track22RecoverCostShort

/-!
# A recovery at a product with a third factor or a linear bound on an interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def TripleReturn (n z q b : ℕ) : Prop :=
  ∃ i, ShortJump z (2*b) i ∧ ShiftTriple i ∧
    ∀ v, 3*z ≤ v → v < 3*q → Q 2 z < Q 2 v ∧ Q 2 z < bothBounds n 2 i (Q 2 i) (v-i)

theorem FirstTie.cost_return (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6630 ≤ z) (hu : 2*z ≤ q) (hd : Q 2 (3*q) < Q 2 z)
    (ht : (2*z+2)/3 ≤ b) (hl : 4*b ≤ 3*z)
    (he : ¬ Earlier n) (hc : ¬ TripleReturn n z q b) :
    Q 2 b < 24*(2*b-z) := by
  obtain ⟨i,hi⟩ := h.short_jump (t:=2*b) hp hz hu hd (by omega) (by omega)
  by_contra! hh
  refine hc ⟨i,hi,h.cost_triple hi hl hh,?_⟩
  exact fun _ hv hw => (h.jump_recovery hu (by omega) hi hv hw he).2

theorem FirstTie.cost_early (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6630 ≤ z) (hu : 2*z ≤ q) (hd : Q 2 (3*q) < Q 2 z)
    (ht : (2*z+2)/3 ≤ b) (hl : 4*b ≤ 3*z)
    (he : ¬ Earlier n) (hc : ¬ TripleReturn n z q b) :
    524288 < 24*(2*b-z) ∧ a z < 2*(b*(24*(2*b-z))^(3*Nat.log 2 b)) := by
  have hv := h.cost_return hp hz hu hd ht hl he hc
  have hn := h.binary.1
  have hr := double_record
  have hh := h.lower (by decide : 2 ≤ 2) (by decide : 2 < 1473) (by omega : 3*1473 ≤ b) (by omega)
  have hd' : TriplingCap b (24*(2*b-z)) := by
    refine ⟨by omega,by omega,?_⟩
    intro d hm ha
    by_cases ho : 2 < d
    · have := h.lower (by decide : 2 ≤ 2) ho (by omega : 3*d ≤ b) (by omega)
      omega
    rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
    · rw [show Q 2 1=3 by decide]
      omega
    rw [show Q 2 2=2 by decide]
    omega
  have ha := (h.slow_base hp (by omega) (by omega) hd).trans_le
    (Nat.mul_le_mul_left _ ((term_mono ht).trans (hd'.total (Nat.le_refl _))))
  exact ⟨by omega,ha⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.cost_return
#print axioms A211384Rounding.LastFall.FirstTie.cost_early
