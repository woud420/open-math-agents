import A211384Track22FiniteTernaryWindow

/-!
# Uniform strict decrease for four odd prime divisors starting at three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.ternary_descent (h : Prior n) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hx : 0<x) (hi : 3<r) (hj : r<s) (hk : s<t)
    (hc : SpanSupport 3 r s t x) (heq : d=3*(r*(s*(t*x))))
    (hd : d≤2*u) (he : 5*d≤6*v) (hn : v<n) (hp : SpanPay n d b)
    (hw : ThirdRange n d (b^2*d^3) 900)
    (hu : a u*a v<b*modulus d) : SmallerFour n d (b^2*d^3) := by
  subst d
  rcases h.ternary_four hr hs ht hx hi hj hk hc hd he hn hp hu with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [show 3*(5*(7*(11*x)))=105*(11*x) by omega] at hd he hw hu ⊢
    exact h.tail_window hx hc hd he hn (.inl rfl) hu hw
  · rw [show 3*(5*(7*(13*x)))=105*(13*x) by omega] at hd he hw hu ⊢
    exact h.tail_window hx hc hd he hn (.inr rfl) hu hw
  · rw [show 3*(5*(11*(13*x)))=2145*x by omega] at hd he hw hu ⊢
    exact h.eleven_window hx hc hd he hn hu hw
  rw [show 3*(7*(11*(13*x)))=3003*x by omega] at hd he hp hu
  have ha := hp.1.1 (77*x) (by
    have hh := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 7≤2*(77*x))
      (by omega : 11≤2*(77*x))) (by omega : 39*x≤2*(77*x))
    rw [Nat.pow_succ,Nat.pow_two]
    omega) (by omega)
  rw [Nat.mul_comm b] at hu
  exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ ha)
    (h.ternary_seven hx hc hd he hn)) hu)

theorem ternary_descent_uniform (b k : Nat) :
    ∃ w, ∀ n d r s t x u v, Prior n → IsPrime r → IsPrime s → IsPrime t →
      0<x → 3<r → r<s → s<t → SpanSupport 3 r s t x → d=3*(r*(s*(t*x))) →
      w≤d → d≤2*u → 5*d≤6*v → v<n → a u*a v<b*d^k*modulus d →
      SmallerFour n d (b^2*d^(k*2+3)) := by
  obtain ⟨w,hw⟩ := span_pay_uniform b k
  obtain ⟨m,hm⟩ := third_range_uniform (b^2) (k*2+3) 900
  refine ⟨w+m,?_⟩
  intro n d r s t x u v h hr hs ht hx hi hj hk hc heq hl hd he hn hu
  have hh := hm n d h (by omega)
  rw [Nat.pow_add,Nat.pow_mul,←Nat.mul_assoc,←Nat.mul_pow] at hh ⊢
  exact h.ternary_descent hr hs ht hx hi hj hk hc heq hd he hn (hw n d h (by omega)) hh hu

end A211384Rounding
#print axioms A211384Rounding.Prior.ternary_descent
#print axioms A211384Rounding.ternary_descent_uniform
