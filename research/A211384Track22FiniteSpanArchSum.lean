import A211384Track22FiniteSpanArchLimit

/-!
# The costs of two clusters add via tripling transfer
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b B i j : Nat} {e l : Finset Nat}

theorem span_arch_sum (ht : b*x<6*y) (hh : x^m*y^(k+1)≤6^m*(b^k*(b*b))) (hx : 0<x) :
    x^(m+(k+1))<6^(m+(k+1))*b := by
  have h₀ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left ht
    (by omega : k+1≠0)) (Nat.pow_pos hx (n:=m))
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_left_comm (x^m),
    Nat.mul_left_comm (x^m),←Nat.pow_add] at h₀
  have h₁ := Nat.lt_of_lt_of_le h₀ (Nat.mul_le_mul_left _ hh)
  apply Nat.lt_of_mul_lt_mul_left (a:=b^(k+1))
  exact Nat.lt_of_lt_of_le h₁ (Nat.le_of_eq (by ring))

theorem SpanFall.arch_sum (h : SpanFall q z) (hq : 24*B^2≤q)
    (hl : ∀ j∈l, SpanGridPoint z B j ∧ (SpanPoint z j ∨ ∃ r, SpanPoint z r ∧ j=2*r) ∧ i<j ∧ j<k)
    (hi : SpanGridPoint z B i) (hg : SpanGridPoint z B k) (hk : i<k)
    (ha : SpanPoint z i) (hb : SpanPoint z j)
    (hc : SpanArchRow (z-1) (Q 2 z) u v e) (hy : j≤2*i)
    (hm : 0<m) (hx : q*k≤m*u) (hh : 3*(m*u)≤2*(q*j))
    (hu : 1<u) (hs : u≤v) (ht : 2*v+4*(z-1)≤3*u) :
    a (z-1)^(l.card+(e.card+1)) < 6^(l.card+(e.card+1)) * Q 2 z := by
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
  have h₇ := h.1.before.span_arch_power (by omega : 1<z-1) hu hs (by omega) hc ht
  apply span_arch_sum h.2.2 _ (positive (by omega))
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₇)
  rw [Nat.mul_left_comm,Nat.mul_left_comm (6^l.card)]
  exact Nat.mul_le_mul_left _ h₅

end A211384Rounding
#print axioms A211384Rounding.span_arch_sum
#print axioms A211384Rounding.SpanFall.arch_sum
