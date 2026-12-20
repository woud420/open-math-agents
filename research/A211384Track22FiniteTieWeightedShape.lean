import A211384Track22FiniteTieWeightedFee

/-!
# Only the four smallest primes can avoid four odd divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_weight_even (h : Prior n)
    (hr : IsPrime r) (hs : IsPrime s) (hu : IsPrime u)
    (hf : 3≤r) (hi : r<s) (hj : s<u) (hv : 11≤u) (hy : 0<y)
    (hc : OddSupport r s u y)
    (hn : v<n) (hl : TiePaid n (2*(r*(s*(u*y)))) x) (hd : 5*(2*(r*(s*(u*y))))≤6*v)
    (he : 2*(r*(s*(u*y)))≤2*w) :
    Q 2 (15*x)*(6*(2*(r*(s*(u*y))))^2)*modulus (2*(r*(s*(u*y))))≤a w*a v := by
  have hh := h.tie_weight_fee hr hs hu hf hi hj hv hy hn hl hd
  have ha := Nat.le_trans (Nat.mul_le_mul_right _ (span_fee hr.large hs.large hu.large hy hc)) hh
  have h₀ := hl.2.2
  rw [←pitch (by decide : 1<2) (by omega)]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul
    (term_mono (by omega)) ha)

theorem Prior.tie_weight_shape (h : Prior n)
    (hd : d≤2*w) (he : 5*d≤6*v) (hn : v<n) (hl : w<n)
    (hw : TiePaid n d x) (hu : a w*a v<Q 2 (15*x)*(6*d^2)*modulus d) :
    SpanOdd d ∨ ∃ y, d=210*y ∧ 0<y ∧ OddSupport 3 5 7 y := by
  by_cases h₀ : SpanOdd d
  · exact .inl h₀
  have hh := h.tie_weight_four hd he hn hl hw hu
  have hz := hw.2.2
  obtain ⟨r,s,u,z,hr,hs,hp,hf,hi,hj,hz,⟨y,rfl⟩,hc,rfl⟩ :=
    tie_four_support (by omega) hh h₀
  have ha : OddSupport r s u y := by
    intro p hp ho hp'
    apply hc _ hp ho
    rw [Nat.mul_left_comm u 2, Nat.mul_left_comm s 2, Nat.mul_left_comm r 2]
    exact Nat.dvd_trans hp' (Nat.dvd_mul_left ..)
  rw [Nat.mul_left_comm u 2,Nat.mul_left_comm s 2,Nat.mul_left_comm r 2] at he hd hu hw ⊢
  have h₁ : u<11 := Nat.lt_of_not_ge fun hv=>Nat.not_lt_of_ge (h.tie_weight_even
    hr hs hp hf hi hj hv (by omega) ha hn hw he hd) hu
  have h₂ := lane_small_prime hp (by omega)
  have h₃ := lane_small_prime hs (by omega)
  have h₄ := odd_prime_not_even hr (by omega)
  obtain ⟨rfl,rfl,rfl⟩ := (by omega : r=3 ∧ s=5 ∧ u=7)
  exact .inr ⟨y,by omega,by omega,ha⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_weight_even
#print axioms A211384Rounding.Prior.tie_weight_shape
