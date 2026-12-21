import A211384Track22FiniteReturnSlopeSum

/-!
# No extra pitch is possible at a prime intervening index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- At an odd prime the greedy step is one, so the binary quotient has
to take exactly its least nondecreasing value at the next pitch. -/
theorem return_step_prime (hi : 2≤ i) (hp : IsPrime (2*i+1))
    (hh : Q 2 i≤Q 2 (i+1)) :
    Q 2 (i+1)=Q 2 i+returnRound i := by
  have h₁ : a (2*i+1)-a (2*i)=1 := by rw [prime_step hp (by omega)];simp
  have h₂ : 1<Q 2 i := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a i)
    rw [Nat.one_mul,quot]
    have ht := gap (by omega : i≤2*i)
    omega
  have h₃ := gap (by omega : i≤ i+1)
  have h₄ := Nat.le_mul_of_pos_right (Q 2 i) (by omega : 0<a (i+1)-a i)
  have h₅ := positive (by omega : 0< i)
  have h₆ := return_step_tiny hi hh (by omega)
  rw [returnStep,if_neg (by omega)] at h₆
  exact h₆

theorem Peak.return_prime_round (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hl : q*(z-1)≤ i) (hu : i+1<q*z)
    (hp : IsPrime (2*i+1)) :
    Q 2 (i+1)=Q 2 i+returnRound i := by
  have hm := h.pair.right.large
  have hr := Nat.le_mul_of_pos_right q (by omega : 0<z-1)
  exact return_step_prime (by omega) hp (h.return_slope_order hz hb hs hf he hl
    (by omega) hu)

end A211384Rounding
#print axioms A211384Rounding.return_step_prime
#print axioms A211384Rounding.Peak.return_prime_round
