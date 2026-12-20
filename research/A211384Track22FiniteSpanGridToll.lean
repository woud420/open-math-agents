import A211384Track22FiniteSpanGridTotal

/-!
# Minimum size of the opposite quotient accounting for every short odd divisor
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat} {e : Finset Nat}

theorem Peak.span_grid_toll (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 24*B^2≤q) (hb : 2^k≤B)
    (he : ∀ r∈e, SpanOddDiv z r ∧ r≤B) :
    a (z-1)^(2*e.card)*(Q 2 (z-1)^k*a (z-1))<6^(2*e.card)*(7*Q q z) := by
  have ha := (h.area_short hz hs hf hh).fall (h.crossing (by omega))
    (by have := step_base_size (by omega : 26≤z);omega) hd
  have h₀ := (show SpanFall q z from ⟨h,hz,hd⟩).rows_all hq hb he
  apply Nat.lt_of_mul_lt_mul_right (a:=a z)
  rw [Nat.mul_assoc,Nat.mul_right_comm (Q .. ^ k),←Nat.mul_assoc,Nat.mul_assoc (6^_),
    Nat.mul_assoc 7,quot]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h₀)
  rw [Nat.mul_assoc (6^_), Nat.mul_comm _ (a (z-1))]
  exact Nat.mul_lt_mul_of_pos_left (ha.jump h) (Nat.pow_pos (by decide))

theorem Peak.span_grid_toll_pow (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 24*B^2≤q) (hb : 2^k≤B)
    (he : ∀ r∈e, SpanOddDiv z r ∧ r≤B) :
    a (z-1)^(2*e.card+2*k+1)<6^(2*e.card)*12^k*7*Q q z := by
  have hv := slot_gcd h
  have h₁ := step_base_size (by omega : 26≤z)
  have h₂ : a (z-1)≤2*Q 2 z := by omega
  have h₃ : a (z-1)^2≤12*Q 2 (z-1) := by
    rw [Nat.pow_two]
    have ht := Nat.mul_le_mul_right (a (z-1)) h₂
    rw [Nat.mul_assoc] at ht
    omega
  have h₄ := Nat.pow_le_pow_left h₃ k
  rw [Nat.mul_pow,← Nat.pow_mul] at h₄
  have h₅ := Nat.mul_le_mul_left (a (z-1)^(2*e.card)) (Nat.mul_le_mul_right (a (z-1)) h₄)
  rw [Nat.add_assoc,Nat.pow_add,Nat.pow_succ]
  apply Nat.lt_of_le_of_lt h₅
  rw [Nat.mul_assoc (12^k), Nat.mul_left_comm _ (12^k), Nat.mul_assoc _ 7, Nat.mul_comm _ (12^k),Nat.mul_assoc (12^k)]
  exact Nat.mul_lt_mul_of_pos_left (h.span_grid_toll hz hs hf hh hd hq hb he) (Nat.pow_pos (by decide))

end A211384Rounding
#print axioms A211384Rounding.Peak.span_grid_toll
#print axioms A211384Rounding.Peak.span_grid_toll_pow
