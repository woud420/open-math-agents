import A211384Track22FiniteSpanHigh
import A211384Track22FiniteLaneShape
import A211384Track22FiniteLaneHigh

/-!
# A large square jump with four odd prime factors needs a fifth prime
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_fifth (h : Prior n) (hi : 0<d) (ho : SpanOdd d)
    (hn : d≤n) (hu : a (d-1)^2<4*modulus d) : FifthFactor d := by
  obtain ⟨p,r,s,t,fp,fr,fs,ft,hl,hr,hs,ht⟩ := ho
  obtain ⟨x,hx⟩ := fp.four fr fs ft hr hs ht
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hx
  have hh : 0<p*(r*(s*(t*x))) := by omega
  have hx' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hh)))
  by_cases hc : SpanSupport p r s t x
  · have h₁ := h.span_high fp.prime fr.prime fs.prime ft.prime hx' hl hr hs ht hc hx hn
    have h₂ := Nat.mul_le_mul (by omega : 4≤r) (Nat.mul_le_mul (by omega : 5≤s) hx')
    have h₃ := above (by omega : 1<r*(s*x))
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right _
      (by omega : 4≤a (r*(s*x)))) h₁) hu)
  unfold SpanSupport at hc
  push Not at hc
  obtain ⟨j,hj,hj',hj'',ha,hb,hd'⟩ := hc
  have hf : Factor d j := ⟨hj,by rw [hx];exact Nat.dvd_trans hj'' (Nat.dvd_mul_left ..)⟩
  exact ⟨p,r,s,t,j,fp,fr,fs,ft,hf,hl,hr,hs,ht,hj',ha,hb,hd'⟩

theorem Peak.span_fifth (h : Peak p q d) (hz : 26≤d)
    (hs : (test p q d).oneSided (a (d-1)+2))
    (hf : (test p q d).fits (a (d-1)+2))
    (hh : a (d-1)<2*(slots p q d+1)) (ho : SpanOdd d) : FifthFactor d := by
  have ha := (h.origin_high hz hs hf hh).1
  rw [(h.step_resets (by omega) (by omega) hs hf).1] at ha
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  exact h.before.span_fifth (by omega) ho
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))) ha

end A211384Rounding
#print axioms A211384Rounding.Prior.span_fifth
#print axioms A211384Rounding.Peak.span_fifth
