import A211384Track22FiniteFiveAlt

/-!
# Every even modulus with five prime factors is too small
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.five_even (h : Prior n)
    (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t) (hu : IsPrime u)
    (hl : 2<r) (hi : r<s) (hj : s<t) (hk : t<u) (hx : 0<x)
    (hc : SpanFive 2 r s t u x)
    (hd : 2*(r*(s*(t*(u*x))))≤420*y) (hn : 420*y<n) :
    8*(2*(r*(s*(t*(u*x)))))*modulus (2*(r*(s*(t*(u*x)))))≤
      a (231*y)*a (165*y)*a (105*y) := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (span_delete_five twoPrime hr.large
    hs.large ht.large hu.large hx hc))
  have h₁ := lane_small_prime hs (by omega)
  have h₂ := lane_small_prime ht (by omega)
  have h₃ := lane_small_prime hu (by omega)
  have h₄ := odd_prime_not_even hr (by omega)
  by_cases he : t=7
  · have h₅ : r=3 := by omega
    have h₆ : s=5 := by omega
    subst t r s
    exact five_even_low (by omega) hx hd
  by_cases hv : 2*s≤u ∨ 9≤s
  · exact h.five_even_main (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hv hx hd hn
  have h₅ : s=7 := by omega
  have h₆ : t=11 := by omega
  have h₇ : u=13 := by omega
  subst s t u
  rcases (by omega : r=3 ∨ r=5) with rfl|rfl
  · exact h.five_even_three hx hd hn
  exact h.five_even_five hx hd hn

end A211384Rounding
#print axioms A211384Rounding.Prior.five_even
