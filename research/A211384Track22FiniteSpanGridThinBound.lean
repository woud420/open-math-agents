import A211384Track22FiniteSpanGridThinTail

/-!
# A logarithmic divisor bound in the number of distinct large primes
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat}

theorem Peak.span_thin_bound (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 24*B^4≤q) (hb : 5≤B) :
    (spanSmall z B).card ≤ 20*B.log2+30*(spanTailSet z B).card := by
  let t := Nat.log 5 B
  let m := (spanTailSet z B).card/t+1
  have ht : 0<t := Nat.log_pos (by decide) hb
  have hm : (spanTailSet z B).card≤m*t := by
    rw [Nat.mul_comm]
    exact (Nat.lt_mul_div_succ _ ht).le
  have h₀ := (h.span_thin_tail hz hs hf hh hd hq (Nat.pow_log_le_self 5 (by omega))
    ht (Nat.succ_pos _) hm).small
  have h₁ : B.log2≤6*t := by
    have h₂ := Nat.lt_pow_succ_log_self (by decide : 1<5) B
    have h₃ := Nat.lt_of_lt_of_le h₂
      (Nat.pow_le_pow_left (by decide : 5≤2^3) _)
    rw [←Nat.pow_mul] at h₃
    have h₄ : Nat.log 2 B<3*(t+1) := Nat.log_lt_of_lt_pow (by omega) h₃
    rw [Nat.log2_eq_log_two]
    omega
  have h₂ : 2≤B.log2 := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have h₃ : m*t≤(spanTailSet z B).card+t := by
    unfold m
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have h₄ := Nat.mul_le_mul_left (m-1) (by omega : 2*B.log2+3≤15*t)
  rw [Nat.sub_mul,Nat.one_mul,Nat.sub_mul,Nat.one_mul,Nat.mul_left_comm m 15] at h₄
  rw [Nat.mul_add (2*B.log2+3),Nat.mul_comm _ (2*m),Nat.mul_assoc 2 m,
    Nat.mul_comm _ 3] at h₀
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.span_thin_bound
