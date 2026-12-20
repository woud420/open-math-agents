import A211384Track22FiniteTieFarFee

/-!
# Four odd factors or the exceptional even support, uniformly in the cofactor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_fifteen_shape (h : Prior n) (ht : 200000000≤t) (hx : 0<x)
    (hn : 5*(t*x)<n) (hl : 5*(t*x)<d) (hd : d≤6*(t*x))
    (hu : a (3*(t*x))*a (5*(t*x))<Q 2 (15*x)*d*modulus d) :
    SpanOdd d ∨ ∃ y, d=210*y ∧ 0<y ∧ OddSupport 3 5 7 y ∧
      a (21*y)*a (15*y)<Q 2 (15*x)*d*a (30*y) ∧
      a (21*y)*a (35*y)<Q 2 (15*x)*d*a (42*y) := by
  by_cases he : SpanOdd d
  · exact .inl he
  have hh := h.tie_fifteen_four ht hx hn hl hd hu
  obtain ⟨r,s,u,z,hr,hs,hw,hf,hi,hj,hz,⟨y,rfl⟩,hc,rfl⟩ :=
    tie_four_support (by omega) hh he
  have ha : OddSupport r s u y := by
    intro p hp ho hp'
    apply hc _ hp ho
    rw [Nat.mul_left_comm u 2, Nat.mul_left_comm s 2, Nat.mul_left_comm r 2]
    exact Nat.dvd_trans hp' (Nat.dvd_mul_left ..)
  have hb := Nat.mul_left_comm u 2 y
  rw [hb,Nat.mul_left_comm s 2,Nat.mul_left_comm r 2] at hl hd hu ⊢
  have h₁ : u<11 := Nat.lt_of_not_ge fun hv=>Nat.not_lt_of_ge (h.tie_fifteen_even ht hx
    hr hs hw hf hi hj hv (by omega) ha hn hl hd) hu
  have h₂ := lane_small_prime hw (by omega)
  have h₃ := lane_small_prime hs (by omega)
  have h₄ := odd_prime_not_even hr (by omega)
  obtain ⟨rfl,rfl,rfl⟩ := (by omega : r=3 ∧ s=5 ∧ u=7)
  rw [show 2*(3*(5*(7*y)))=210*y by omega] at hd hu ⊢
  exact .inr ⟨y,rfl,by omega,ha,
    h.ratio_middle (by omega) ha (by omega) (by omega) hn hu,
    h.ratio_last (by omega) ha (by omega) (by omega) hn hu⟩

theorem Prior.tie_fifteen_refined (h : Prior n) (ht : 200000000≤t) (hx : 0<x)
    (hc : OddSupport 3 5 t x) (hn : 15*(t*x)<n)
    (hm : a (2*(15*(t*x)))=modulus (2*(15*(t*x))))
    (hu : a (15*(t*x)-1)<2*Q 2 (15*(t*x))) :
    ∃ d, 5*(t*x)<d ∧ d≤6*(t*x) ∧ a (3*(t*x))*a (5*(t*x))<Q 2 (15*x)*d*modulus d ∧
      (SpanOdd d ∨ ∃ y, d=210*y ∧ 0<y ∧ OddSupport 3 5 7 y ∧
      a (21*y)*a (15*y)<Q 2 (15*x)*d*a (30*y) ∧
      a (21*y)*a (35*y)<Q 2 (15*x)*d*a (42*y)) := by
  obtain ⟨d,hd,hj,_,he⟩ := h.tie_fifteen_uniform ht hx hc hn hm hu
  exact ⟨d,hd,hj,he,h.tie_fifteen_shape ht hx (by omega) hd hj he⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_fifteen_shape
#print axioms A211384Rounding.Prior.tie_fifteen_refined
