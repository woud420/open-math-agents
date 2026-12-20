import A211384Track22FiniteSpanNearCorner

/-!
# An explicit lower bound on the candidate, via its half-index predecessor
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem SpanNear.minimum {b : Nat} (h : SpanNear x v b d) (hc : SpanHalf x v)
    (hv : 0<v) (he : FiveOdd d) : 2369851≤d ∧ (x=11*v → 2800733≤d) := by
  obtain ⟨p,r,s,t,u,fp,fr,fs,ft,fu,hl,hr,hs,ht,hu⟩ := he.ordered
  have h₀ := h.1
  have h₁ := h.ordered hc hv fp fr fs hl hr hs
  have h₂ := lane_small_prime ft.prime (by omega)
  have h₃ := lane_small_prime fu.prime (by omega)
  have h₄ := Nat.le_of_dvd (by unfold SpanHalf at hc;omega : 0<d)
    (fp.corner_five fr fs ft fu hr hs ht hu)
  have h₅ := Nat.mul_le_mul h₁.2.1 (Nat.mul_le_mul h₁.2.2
    (Nat.mul_le_mul (by omega : 23≤t) (by omega : 29≤u)))
  refine ⟨Nat.le_trans (Nat.mul_le_mul h₁.1 h₅) h₄,?_⟩
  intro hh
  have h₆ := h.odd hc hv fp (by omega)
  have h₇ := lane_small_prime fp.prime (by omega)
  exact Nat.le_trans (Nat.mul_le_mul (by omega : 13≤p) h₅) h₄

def SpanNearFive (x v b : Nat) := SpanHalf x v ∧ a (105*x)≠modulus (105*x) ∧
  (x=11*v → 2425≤v) ∧ 1737≤v ∧ 4739704≤210*x ∧
  ∃ d, SpanNear x v b d ∧ FiveOdd d ∧ 2369851≤d ∧ (x=11*v → 2800733≤d)

theorem Prior.span_near_minimum {b : Nat} (h : Prior n) (hv : 0<v)
    (hn : 210*x≤n) (hb : SpanSmallFee x b) (hc : SpanNarrow x v b) :
    SpanNearFive x v b := by
  obtain ⟨hc,ha,d,hd⟩ := hc
  have hh := h.span_near_five_odd hc hv hn hb hd
  have hl := hd.minimum hc hv hh
  have hi := hd.1
  refine ⟨hc,ha,?_,?_,?_,d,hd,hh,hl⟩
  · intro hy
    have := hl.2 hy
    omega
  · unfold SpanHalf at hc
    omega
  omega

end A211384Rounding
#print axioms A211384Rounding.SpanNear.minimum
#print axioms A211384Rounding.Prior.span_near_minimum
