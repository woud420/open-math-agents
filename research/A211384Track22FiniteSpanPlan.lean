import A211384Track22FiniteSpanSection

/-!
# Passing from a rectangle certificate to a smaller obstruction
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_plan (h : Prior n) (hp : IsPrime p)
    (hr : 1<r) (hs : 1<s) (ht : 1<t) (hx : 0<x)
    (hf : SpanPlan p r s t) (hc : SpanSupport p r s t x) (heq : d=p*(r*(s*(t*x))))
    (hd : d≤2*u) (he : 5*d≤6*v) (hn : v<n)
    (hu : a u*a v<w*modulus d) (hw : ThirdRange n d (w^2*d^3) 900)
    (hy : d≤((r*s)*x)^3) (hh : 6≤d) : SmallerFour n d (w^2*d^3) := by
  obtain ⟨l,i,j,k,m,f,g,hf,hg⟩ := hf
  subst d
  have hj := h.span_layout_loss hp hr hs ht hx hf hc hd he hn hu
  have hl := Nat.mul_le_mul_right ((r*s)*x) (Nat.mul_le_mul hp.large ht)
  rw [show (p*t)*((r*s)*x)=p*(r*(s*(t*x))) by ac_rfl] at hl
  have hn' : (r*s)*x<n := by omega
  have ha := (hw.self (by decide)).1.1 _ (Nat.le_trans hy
    (Nat.pow_le_pow_left (by omega : (r*s)*x≤2*((r*s)*x)) 3)) hn'
  have hb : 6*w≤a ((r*s)*x) := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.le_trans hh
      (Nat.le_self_pow (by decide) _))) ha
  rw [show p*(r*(s*(t*x)))=p*(r*(s*t))*x by ac_rfl] at hw hh he ⊢
  rcases hg with h₁|h₁
  · exact h.span_return hx h₁ hh (by omega) hn' hb hw hj
  rw [Nat.mul_right_comm w] at hj
  exact h.span_return hx h₁ hh (by omega) hn' hb hw hj

end A211384Rounding
#print axioms A211384Rounding.Prior.span_plan
