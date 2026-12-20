import A211384Track22FiniteSpanWindowTailPrice

/-!
# Two scales for predecessor comparisons
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

structure SpanTailPay (x v b : Nat) : Prop where
  paid : 48*b≤a (140*v)
  upper : ∀ p k, 0<p → 15≤k → p*(p*k)≤105*x → p*k≤28*x → 48*b*Q p k≤a (28*x)
  lower : ∀ k, 15≤k →22*k<105*x →48*b*Q 2 k≤a (140*v)

theorem Prior.span_tail_pay (h : Prior n) (hn : 210*x≤n) (hx : SpanHalf x v) (hv : 0<v)
    (ho : l.Pairwise (· > ·)) (hs : SpanFiveSkip (58^4) l)
    (hl : ∀ i∈l, 15≤ i ∧ 200000*i≤x) :
    SpanTailPay x v (fee 3 l) := by
  unfold SpanHalf at hx
  have ht : ∀ p k, 0<p → 15≤k → p*(p*k)≤2*(140*v) → p*k≤140*v →
      48*fee 3 l*Q p k≤a (140*v) := by
    intro p k hp hk h₁ h₂
    refine h.span_tail_price (by omega) ho hs ?_ hk hp h₂
    intro i hi
    obtain ⟨hi',hl'⟩ := hl i hi
    refine ⟨hi',by omega,?_⟩
    have hh := Nat.mul_le_mul h₁ (by omega : 1800000*i≤140*v)
    rw [show p*(p*k)*(1800000*i)=2*(900000*(p*(p*k))*i) by ring] at hh
    rw [show 2*(140*v)*(140*v)=2*(140*v*(140*v)) by ring] at hh
    omega
  refine ⟨?_,?_,?_⟩
  · have := ht 1 15 (by decide) (by decide) (by omega) (by omega)
    rw [show Q 1 15=1 by decide,Nat.mul_one] at this
    exact this
  · intro p k hp hk h₁ h₂
    refine h.span_tail_price (by omega) ho hs ?_ hk hp h₂
    intro i hi
    obtain ⟨hi',hl'⟩ := hl i hi
    refine ⟨hi',by omega,?_⟩
    have hh := Nat.mul_le_mul (by omega : p*(p*k)≤4*(28*x)) (by omega : 3600000*i≤28*x)
    rw [show p*(p*k)*(3600000*i)=4*(900000*(p*(p*k))*i) by ring] at hh
    rw [show 4*(28*x)*(28*x)=4*(28*x*(28*x)) by ring] at hh
    omega
  · intro k hk hh
    exact ht 2 k (by decide) hk (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_tail_pay
