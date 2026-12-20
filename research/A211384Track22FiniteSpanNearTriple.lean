import A211384Track22FiniteSpanNearWide

/-!
# A uniform packing for all odd prime triples starting at seventeen
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

set_option maxHeartbeats 800000 in
theorem Prior.span_near_triple (h : Prior n) {j : Nat}
    (hn : 210*x≤n) (hd : 2*d<105*x)
    (hs : IsPrime s) (ht : IsPrime t) (hu : IsPrime u)
    (hl : 17≤s) (hi : s<t) (ho : t<u)
    (hk : d=s*k) (hm : d=t*m) (hj : d=u*j) (ha : 300≤j) :
    Q 2 k*Q 2 m*Q 2 j≤a (28*x) := by
  have h₁ := lane_small_prime hs (by omega)
  have h₂ := lane_small_prime ht (by omega)
  have h₃ := lane_small_prime hu (by omega)
  have h₄ := Nat.mul_le_mul_right k hl
  have h₅ := Nat.mul_le_mul_right m (by omega : 19≤t)
  have h₆ := Nat.mul_le_mul_right j (by omega : 23≤u)
  have h₇ := span_room_le (by omega : 0<s) hk hm (by omega : 1*s≤1*t)
  have h₈ := span_room_le (by omega : 0<t) hm hj (by omega : 1*t≤1*u)
  by_cases he : 2*k≤3*m
  · by_cases hf : 14*m≤28*x
    · exact h.span_near_cluster (by omega) (by omega) (by omega) (by omega)
        (by omega) he hf hn
    have ht' : t≤23 := by
      by_contra! hg
      have := Nat.mul_le_mul_right m (by omega : 29≤t)
      omega
    have := span_room_le (by omega : 0<s) hk hj (by omega : 115*s≤95*u)
    exact h.span_near_tight (by omega) (by omega) (by omega) (by omega) (by omega)
      he (by omega) hn (by omega) (by omega) (by omega)
  by_cases hf : 10*k≤28*x
  · exact h.span_near_loose (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hf hn
  by_cases hg : 2*j≤k
  · exact h.span_near_wide (by omega) (by omega) (by omega)
      (by omega) hg (by omega) hn (by omega)
  have hs' : s=17 := by
    by_contra hh
    have := Nat.mul_le_mul_right k (by omega : 19≤s)
    omega
  have hu' : u<34 := by
    by_contra! hh
    have := span_room_le (by omega : 0<s) hk hj (by omega : 2*s≤1*u)
    omega
  have ht' : 25<t := by
    by_contra! hh
    have := span_room_le (by omega : 0<t) hm hk (by omega : 2*t≤3*s)
    omega
  have h₉ := span_small_prime hu (by omega) (by omega)
  have h₁₀ := Nat.mul_le_mul_right m (by omega : 29≤t)
  have h₁₁ := span_room_le (by omega : 0<t) hm hk (by omega : 68*t≤116*s)
  exact h.span_near_middle (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hn (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_near_triple
