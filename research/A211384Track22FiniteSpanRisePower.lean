import A211384Track22FiniteSpanRiseFirst

/-!
# A polynomial obstruction from the smallest deleted prime
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_rise_power (h : Prior n) {l : List Nat} (hx : 26≤x)
    (hp : IsPrime p) (hm : a (p*x)=modulus (p*x)) (hn : p*x<n)
    (hl : ∀ i, i∈l ↔ Removed p x i)
    (ha : a (x-1)^2<4*a x) (hr : 0<r) (hrp : r≤p)
    (hd : ∀ i, Removed p x i → 3≤ i ∧ r*i≤x) :
    p*r^l.length ≤ 2*(27*p)^l.length := by
  obtain ⟨c,hc,ho,hc₁,hc₂⟩ := span_odd_round hr hrp
  have hv : ∀ i, Removed p x i → 3≤ i ∧ p*i≤c*x := by
    intro i hi
    exact ⟨(hd i hi).1,Nat.le_trans (Nat.mul_le_mul_right i hc₁)
      (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (hd i hi).2)⟩
  have hi := h.span_rise_uniform hx hp hm hn hl hc ho hv ha
  apply Nat.le_trans (Nat.mul_le_mul_right _ hi)
  rw [Nat.mul_assoc 2,←Nat.mul_pow,Nat.mul_assoc 9]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by rw [show (27:Nat)=9*3 by decide,Nat.mul_assoc];exact Nat.mul_le_mul_left _ hc₂) _)

theorem Peak.span_rise_sides (h : Peak p q x) {l : List Nat} (hx : 26≤x)
    (hs : (test p q x).oneSided (a (x-1)+2))
    (hf : (test p q x).fits (a (x-1)+2))
    (hh : a (x-1)<2*(slots p q x+1))
    (hl : ∀ i, i∈l ↔ Removed p x i) (hw : l.Pairwise (· < ·))
    (hr : 0<r) (hrp : r≤p) (he : x=r*d)
    (hd : ∀ i, Removed p x i → 3≤ i ∧ r*i≤x)
    (hu : 6*9^l.length<r) :
    p*r^l.length ≤ 2*(27*p)^l.length ∧
    ∃ s, IsPrime s ∧ s≠r ∧ s<p ∧ s∣x := by
  have hn := lt_index h.pair.right.large (Nat.mul_pos (by have := h.pair.left.large;omega : 0<p)
    (by omega : 0<x))
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at hn
  have ha := (h.origin_high hx hs hf hh).1
  have hm := (h.step_resets (by omega) (by omega) hs hf).2.1
  refine ⟨h.before.span_rise_power hx h.pair.left hm hn hl ha hr hrp hd,?_⟩
  apply Classical.byContradiction
  intro hb
  apply Nat.not_le_of_lt hu
  apply h.before.span_rise_first hx h.pair.left hm hn hl hw ha
    (fun i hi=>(hd i hi).1) hr he hrp
  intro i hi hi'
  have hv := (hd i hi).1
  obtain ⟨s,h₁,h₂,h₃⟩ := hi
  have h₄ : s≠r := by intro he';subst s;exact hi' (Nat.mul_left_cancel hr (h₃.symm.trans he))
  have h₅ : p<s := Nat.lt_of_not_ge fun hf=>hb ⟨s,h₁,h₄,by omega,⟨i,h₃⟩⟩
  rw [h₃]
  exact Nat.mul_lt_mul_of_pos_right h₅ (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_rise_power
#print axioms A211384Rounding.Peak.span_rise_sides
