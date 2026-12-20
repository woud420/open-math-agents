import A211384Track22FiniteTieForceHidden

/-!
# How deleting a larger chunk can fund more repetitions of the same charge
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_total_lower (hx : 0<x) : 2^tieTotal x≤x := by
  conv => rhs;rw [Nat.prod_primeFactors_pow_factorization hx.ne']
  rw [tieTotal,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun r hr=>Nat.log2_self_le (Nat.pow_pos
    (Nat.mem_primeFactors.mp hr).1.pos).ne'

theorem tie_visible_weight (hi : i∣x) (hx : 0<x) (w : Nat)
    (hl : (w.factorial^w*i)^(k+1)<x^k) :
    tieTotal x<2*(k+1)*(∑ r ∈ tieVisible x w i, tieWeight x r) := by
  have h₁ := Nat.pow_le_pow_left (tie_visible_bound hi hx w) (k+1)
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.pow_succ x] at h₁
  have h₂ := Nat.lt_of_le_of_lt h₁ (Nat.mul_lt_mul_of_pos_left hl (Nat.two_pow_pos _))
  rw [Nat.mul_comm _ (x^k)] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_left h₂
  have h₄ := Nat.lt_of_le_of_lt (tie_total_lower hx) h₃
  rw [Nat.mul_right_comm 2 _ (k+1)] at h₄
  exact Nat.lt_of_not_ge (fun he=>Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) he) h₄)

theorem tie_chunk_price (p t : Nat) (hr : r∈x.primeFactors) :
    (2*p+1)^t≤tieChunk (tieThreshold p t) r := by
  let w := tieThreshold p t
  have hh := (Nat.mem_primeFactors.mp hr).1.two_le
  rw [tieChunk]
  split
  · exact Nat.le_trans (Nat.lt_two_pow_self (n:=w)).le (Nat.pow_le_pow_left hh _)
  rw [Nat.pow_one]
  exact Nat.le_of_not_lt (by assumption)

theorem Prior.tie_repeat_fee (h : Prior n) (hp : 1<p) (hi : 1< i)
    (hv : (2*p+1)^t*i≤v) (hn : v<n) : Q p i^t*a i≤a v := by
  have hh := h.tie_lift_repeat (by omega : 0<2*p+1) (by omega) hi (by decide : 0<1)
    (show (2*p+1)^t*(1*i)<n by rw [Nat.one_mul];omega)
  rw [Nat.one_mul] at hh
  have he := quotient_spacing (by omega : 0< i) (by omega : 0<p) (by omega : p≤2*p+1)
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : Q p i≤Q (2*p+1) i) t))
    (Nat.le_trans hh (term_mono hv))

end A211384Rounding
#print axioms A211384Rounding.tie_total_lower
#print axioms A211384Rounding.tie_visible_weight
#print axioms A211384Rounding.tie_chunk_price
#print axioms A211384Rounding.Prior.tie_repeat_fee
