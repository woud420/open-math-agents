import A211384Track22FiniteSpanArchTrim

/-!
# A tripling interval charges two additional powers of the predecessor
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b i j B : Nat} {l : Finset Nat}

theorem span_arch_debt (ht : b*x<6*y) (hh : x^k*y^2≤6^k*b^3) (hx : 0<x) :
    x^(k+2)<6^(k+2)*b := by
  have h₀ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left ht
    (by decide : (2:Nat)≠0)) (Nat.pow_pos hx (n:=k))
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_left_comm (x^k),
    Nat.mul_left_comm (x^k),←Nat.pow_add] at h₀
  have h₁ := Nat.lt_of_lt_of_le h₀ (Nat.mul_le_mul_left _ hh)
  rw [Nat.pow_add,Nat.pow_add]
  apply Nat.lt_of_mul_lt_mul_left (a:=b^2)
  rw [←Nat.pow_add]
  exact Nat.lt_of_lt_of_le h₁ (Nat.le_of_eq (by ring))

theorem SpanFall.arch_budget (h : SpanFall q z) (hq : 24*B^2≤q)
    (hl : ∀ j∈l, SpanGridPoint z B j ∧ (SpanPoint z j ∨ ∃ r, SpanPoint z r ∧ j=2*r) ∧ i<j ∧ j<k)
    (hi : SpanGridPoint z B i) (hg : SpanGridPoint z B k) (hk : i<k)
    (ha : SpanPoint z i) (hb : SpanPoint z j) (hc : SpanPoint z w)
    (hy : j≤2*i) (hs : 10*z≤q*w) (ht : 3*(k+w)≤2*j) :
    a (z-1)^(l.card+2)<6^(l.card+2)*Q 2 z := by
  have hz := h.2.1
  let u := q*w-2*(z-1)
  have h₀ := Nat.mul_le_mul_left q ht
  rw [Nat.mul_left_comm q 3, Nat.mul_add,Nat.mul_left_comm q 2] at h₀
  have h₁ := hi.low hq
  have h₂ := Nat.mul_le_mul_left q hk.le
  obtain ⟨m,hm,h₃,h₄⟩ := ceil_mul (by unfold u;omega : 0<u) (by omega : 0<q*k)
  apply span_arch_debt h.2.2 _ (positive (by omega))
  exact h.arch_trim hq hl hi hg hk ha hb (h.low hc) hy hm h₃
    (by unfold u at *;omega) (by unfold u;omega) (by unfold u;omega)

end A211384Rounding
#print axioms A211384Rounding.span_arch_debt
#print axioms A211384Rounding.SpanFall.arch_budget
