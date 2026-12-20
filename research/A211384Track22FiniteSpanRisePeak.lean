import A211384Track22FiniteSpanRiseList
import A211384Track22FiniteLaneEighth

/-!
# The high-slot test for an arbitrary prime side
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Peak.span_rise_uniform (h : Peak p q x) {l : List Nat} (hx : 26≤x)
    (hs : (test p q x).oneSided (a (x-1)+2))
    (hf : (test p q x).fits (a (x-1)+2))
    (hh : a (x-1)<2*(slots p q x+1))
    (hl : ∀ d, d∈l ↔ Removed p x d)
    (hc : 0<c) (ho : ¬2∣c)
    (hd : ∀ d, Removed p x d → 3≤d ∧ p*d≤c*x) :
    p ≤ 2*(9*c)^l.length := by
  have hn := lt_index h.pair.right.large (Nat.mul_pos (by have := h.pair.left.large;omega : 0<p)
    (by omega : 0<x))
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at hn
  exact h.before.span_rise_uniform hx h.pair.left
    (h.step_resets (by omega) (by omega) hs hf).2.1 hn hl hc ho hd (h.origin_high hx hs hf hh).1

theorem Peak.span_rise_early (h : Peak p q x) {l : List Nat} (hx : 26≤x)
    (hs : (test p q x).oneSided (a (x-1)+2))
    (hf : (test p q x).fits (a (x-1)+2))
    (hh : a (x-1)<2*(slots p q x+1))
    (hl : ∀ d, d∈l ↔ Removed p x d)
    (hd : ∀ d, Removed p x d → 3≤d ∧ p*d<x) :
    p ≤ 2*3^l.length := by
  have hn := lt_index h.pair.right.large (Nat.mul_pos (by have := h.pair.left.large;omega : 0<p)
    (by omega : 0<x))
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at hn
  exact h.before.span_rise_early hx h.pair.left
    (h.step_resets (by omega) (by omega) hs hf).2.1 hn hl hd (h.origin_high hx hs hf hh).1

theorem Peak.span_rise_large (h : Peak p q x) {l : List Nat} (hx : 26≤x)
    (hs : (test p q x).oneSided (a (x-1)+2))
    (hf : (test p q x).fits (a (x-1)+2))
    (hh : a (x-1)<2*(slots p q x+1))
    (hl : ∀ d, d∈l ↔ Removed p x d)
    (hw : l.Pairwise (· < ·))
    (hd : ∀ d, Removed p x d → 3≤d ∧ p*d<x) :
    ∃ r, IsPrime r ∧ r≠p ∧ r∣x ∧ r≤(2*3^l.length)^l.length+2*2^l.length := by
  apply Classical.byContradiction
  intro he
  have hu := h.span_rise_early hx hs hf hh hl hd
  have ha := Nat.le_trans (slot_gcd h).1 (slot_gcd h).2
  have hb : Q p x * a 2 ≤ a (x-1) := by
    by_cases hp : p=2
    · subst p
      exact h.grid_room hx (k:=l.length) ⟨⟨l,hw,hl,Nat.le_refl _⟩,
        fun r hr hr' hv => Nat.lt_of_not_ge fun hi =>he ⟨r,hr,hr',hv,by omega⟩⟩
        (by omega) hs hf
    have hn := lt_index h.pair.right.large (Nat.mul_pos (by have := h.pair.left.large;omega : 0<p)
      (by omega : 0<x))
    rw [Nat.mul_left_comm,←Nat.mul_assoc] at hn
    apply h.before.grid_odd_room h.pair.left hp h.base (Nat.lt_of_lt_of_le
      (lt_index h.pair.left.large (by omega : 0<x)) (Nat.le_of_lt hn))
      (h.step_resets (by omega) (by omega) hs hf).2.1
      (k:=l.length) ⟨⟨l,hw,hl,Nat.le_refl _⟩,?_⟩ (by decide) (by omega)
      (fun d hr => Nat.le_trans (by decide : 2≤3) (hd d hr).1)
    intro r hr hr' hv
    exact Nat.lt_of_not_ge fun hi => he ⟨r,hr,hr',hv,Nat.le_trans
      (Nat.le_trans hi (Nat.pow_le_pow_left hu _)) (Nat.le_add_right _ _)⟩
  rw [show a 2=3 by decide,Nat.mul_comm _ 3] at hb
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.span_rise_uniform
#print axioms A211384Rounding.Peak.span_rise_early
#print axioms A211384Rounding.Peak.span_rise_large
