import A211384Track22ActualShiftFall

/-!
# An earlier large jump unless the final block is short
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def repeatJump (p z c y : ℕ) : Prop :=
  ∃ j, z < j ∧ j ≤ y ∧ ¬j.Prime ∧ Q p j < c ∧ c ≤ Q p (j-1) ∧
    a z < a j-a (j-1) ∧ a z < modulus j

theorem replay_jump (hb : Prior (p*y)) (hp : IsPrime p) (hz : 1 < z)
    (hc : c ≤ Q p z) (hx : (p+2)*z ≤ x) (hy : x < y) (hl : Q p x < c) :
    repeatJump p z c x := by
  have hh := hp.large
  rw [Nat.add_mul] at hx
  have ht := Nat.mul_le_mul_right z hh
  obtain ⟨j,hj,g,he,hw⟩ := replay_exit hb hp hz hc (by omega : 3*z ≤ x) hy hl
  have hf := hw 1 (by decide) (.inr (by decide)) (by
    rw [Nat.one_mul]
    split at he <;> omega)
  rw [Nat.one_mul] at hf
  refine ⟨j,hj,g.upto,?_,g.low j le_rfl g.upto,g.high,hf⟩
  intro hl'
  have := prime_step (prime_iff.mpr hl') (by omega)
  have := positive (show 0 < z by omega)
  omega

theorem Exit.short_or_repeat (h : Exit p y c i) (hb : Prior (p*y)) (hp : IsPrime p)
    (hz : 1 < z) (hc : c ≤ Q p z)
    (hx : (p+2)*z ≤ (y-1)/v) (hv : 1 < v) (ho : p ≠ 2 ∨ ¬2 ∣ v) :
    v*((y-1)/v) < i ∨ repeatJump p z c ((y-1)/v) := by
  by_cases he : v*((y-1)/v) < i
  · exact .inl he
  have hw := Nat.mul_div_le (y-1) v
  have hm := h.pos
  have hg := (Nat.mul_le_mul_right z (by omega : 1 ≤ p+2)).trans hx
  rw [Nat.one_mul] at hg
  have hh := lt_index hv (show 0 < (y-1)/v by omega)
  have hh' := h.project hb hp (by omega : 1 < (y-1)/v) (by omega : 0 < v)
    ho (by omega) (by omega)
  exact .inr (replay_jump hb hp hz hc hx (by omega) hh')

theorem Exit.odd_short (h : Exit 2 y c i) (hb : Prior (2*y)) (hz : 1 < z)
    (hc : c ≤ Q 2 z) (hy : 12*z < y) :
    y < i+3 ∨ repeatJump 2 z c ((y-1)/3) := by
  rcases h.short_or_repeat hb twoPrime hz hc (by omega : (2+2)*z ≤ (y-1)/3)
    (by decide) (.inr (by decide)) with h'|h'
  · exact .inl (by omega)
  exact .inr h'

theorem Exit.even_short (h : Exit 3 y c i) (hb : Prior (3*y)) (hz : 1 < z)
    (hc : c ≤ Q 3 z) (hy : 10*z < y) :
    y < i+2 ∨ repeatJump 3 z c ((y-1)/2) := by
  rcases h.short_or_repeat hb threePrime hz hc (by omega : (3+2)*z ≤ (y-1)/2)
    (by decide) (.inl (by decide)) with h'|h'
  · exact .inl (by omega)
  exact .inr h'

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.replay_jump
#print axioms A211384Rounding.LastFall.Exit.short_or_repeat
#print axioms A211384Rounding.LastFall.Exit.odd_short
#print axioms A211384Rounding.LastFall.Exit.even_short
