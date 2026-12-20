import A211384Track22FiniteSpanArchChain

/-!
# A straddled tripling interval incurs a linear cost in the number of low centers
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b B i j : Nat} {l : Finset Nat}

theorem Prior.span_arch_power (h : Prior n) (hd : 1<d) (hu : 1<u)
    (hv : u≤v) (hn : 3*u<n) (hl : SpanArchRow d b u v l)
    (hh : 2*v+4*d≤3*u) :
    Q 2 d^(l.card+1)≤b^l.card*Q 3 u := by
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<u))
  rw [Nat.mul_assoc,quot]
  exact Nat.le_trans (h.span_arch_chain hd (by omega) hv (by omega) hl)
    (Nat.mul_le_mul_left _ (term_mono hh))

theorem span_arch_gain (ht : b*x<6*y) (hh : y^(k+1)≤b^k*(b*b)) :
    x^(k+1)<6^(k+1)*b := by
  have h₀ := Nat.pow_lt_pow_left ht (by omega : k+1≠0)
  rw [Nat.mul_pow,Nat.mul_pow] at h₀
  have h₁ := Nat.lt_of_lt_of_le h₀ (Nat.mul_le_mul_left _ hh)
  rw [←Nat.mul_assoc (b^k),←Nat.pow_succ,Nat.mul_left_comm (6^_)] at h₁
  exact Nat.lt_of_mul_lt_mul_left h₁

theorem SpanFall.arch_many (h : SpanFall q z) (hu : 1<u)
    (hv : u≤v) (hl : SpanArchRow (z-1) (Q 2 z) u v l)
    (hh : 2*v+4*(z-1)≤3*u)
    (ha : SpanPoint z i) (hb : SpanPoint z j)
    (hy : j≤2*i) (hm : 0<m)
    (hx : q*i≤m*u) (ht : 3*(m*u)≤2*(q*j)) :
    a (z-1)^(l.card+1)<6^(l.card+1)*Q 2 z := by
  have hz := h.2.1
  have h₀ : q*j≤2*(q*i) := by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left q hy
  have h₁ : 2*(q*j)<2*q*z := by
    obtain ⟨hj,_,r,hr,ho,hj'⟩ := hb
    exact (h.1.joint_low hr ho hj').1
  have h₂ := Nat.mul_pos (by have := h.1.pair.right.large;omega : 0<q) ha.1
  have h₃ := Nat.le_mul_of_pos_left u hm
  have h₄ := h.1.before.span_arch hu h₂ hm h₀ hx ht h₁ (h.low ha) (h.low hb)
  exact span_arch_gain h.2.2 (Nat.le_trans
    (h.1.before.span_arch_power (by omega) hu hv (by omega) hl hh)
    (Nat.mul_le_mul_left _ h₄))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_arch_power
#print axioms A211384Rounding.span_arch_gain
#print axioms A211384Rounding.SpanFall.arch_many
