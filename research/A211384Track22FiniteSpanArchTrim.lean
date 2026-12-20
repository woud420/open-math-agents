import A211384Track22FiniteSpanArchPeak
import A211384Track22FiniteSpanGridCover

/-!
# Account for jumps before the scaled tripling interval
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b i j B : Nat} {l : Finset Nat}

theorem Prior.span_arch_trim (h : Prior n) (hu : 1<u) (hx : 0<x) (hm : 0<m)
    (hi : y≤2*x) (hl : v*a x≤w*a (m*u)) (hh : 3*(m*u)≤2*y) (hn : 2*y<n)
    (ha : Q 2 x≤b) (hb : Q 2 y≤b) : v*Q 3 u≤w*(b*b) := by
  have he := h.scale threePrime hu hm (.inl (by decide)) (by omega)
  apply Nat.le_trans (Nat.mul_le_mul_left _ he)
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos hm (by omega : 0<u)))
  rw [Nat.mul_assoc,quot]
  have h₀ := low_chain hx hi hh ha hb
  rw [←Nat.mul_assoc b] at h₀
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₀)
  rw [Nat.mul_left_comm,Nat.mul_comm w,Nat.mul_assoc (b*b) w]
  exact Nat.mul_le_mul_left _ hl

theorem SpanFall.arch_trim (h : SpanFall q z) (hq : 24*B^2≤q)
    (hl : ∀ j∈l, SpanGridPoint z B j ∧ (SpanPoint z j ∨ ∃ r, SpanPoint z r ∧ j=2*r) ∧ i<j ∧ j<k)
    (hi : SpanGridPoint z B i) (hg : SpanGridPoint z B k) (hk : i<k)
    (ha : SpanPoint z i) (hb : SpanPoint z j)
    (hc : Q 2 w≤Q 2 z) (hy : j≤2*i)
    (hm : 0<m) (hx : q*k≤m*u) (hh : 3*(m*u)≤2*(q*j))
    (hs : u+2*(z-1)≤w) (ht : 2*w+4*(z-1)≤3*u) :
    a (z-1)^l.card * Q 2 (z-1)^2 ≤ 6^l.card * Q 2 z^3 := by
  have hz := h.2.1
  have h₀ := h.cover hq hl hi hg hk
  have h₁ := Nat.le_trans h₀ (Nat.mul_le_mul_left _ (term_mono (Nat.le_trans (Nat.sub_le ..) hx)))
  have h₂ : q*j≤2*(q*i) := by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left q hy
  have h₃ := hi.low hq
  have h₄ : 2*(q*j)<2*q*z := by
    obtain ⟨hj,_,r,hr,ho,hj'⟩ := hb
    exact (h.1.joint_low hr ho hj').1
  have h₅ := h.1.before.span_arch_trim (by omega : 1<u) (by omega) hm h₂ h₁ hh
    h₄ (h.low ha) (h.low hb)
  have h₆ := Nat.le_mul_of_pos_left u hm
  have h₇ := h.1.before.straddle_three (by omega : 1<z-1) hs ht (by omega) hc
  rw [Nat.pow_two,Nat.pow_succ',Nat.pow_two]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₇)
  rw [Nat.mul_left_comm,Nat.mul_left_comm (6^l.card)]
  exact Nat.mul_le_mul_left _ h₅

end A211384Rounding
#print axioms A211384Rounding.Prior.span_arch_trim
#print axioms A211384Rounding.SpanFall.arch_trim
