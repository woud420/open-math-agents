import A211384Track22FiniteSpanBucket

/-!
# Products of greedy multipliers on a full prime-power chain
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def spanBucketCost (u x : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => multiplier (u^k*x)*spanBucketCost u x k

theorem span_bucket_cost_pos (hu : 0<u) (hx : 0<x) :
    0<spanBucketCost u x k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    exact Nat.mul_pos (mul_pos_of_step (Nat.mul_pos (Nat.pow_pos hu) hx)) ih

theorem SpanBucket.all {b : Nat} (h : SpanBucket u (u^k*x) b)
    (hu : 0<u) (hx : 0<x) (hc : ¬u∣x) :
    modulus (u^k*x) ∣ spanBucketCost u x k*b := by
  induction k with
  | zero =>
    apply h.close
    intro y he
    exact False.elim (hc ⟨y,by simpa using he⟩)
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h ⊢
    rw [spanBucketCost]
    apply h.close
    intro y he
    rw [←Nat.mul_left_cancel hu he,←multiplier_eq (Nat.mul_pos (Nat.pow_pos hu) hx),
      Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left _ (ih h.down)

theorem span_fee_positive (hp : 0<p) (hr : 0<r) (hs : 0<s) (ht : 0<t) (hx : 0<x) :
    0<spanFee p r s t x := by
  have hy := Nat.mul_pos ht hx
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (q_pos hp (Nat.mul_pos hs hy))
    (q_pos hp (Nat.mul_pos hr hy))) (q_pos hp (Nat.mul_pos hr (Nat.mul_pos hs hx))))
    (positive (Nat.mul_pos hr (Nat.mul_pos hs hy)))

theorem Prior.span_bucket_bound (h : Prior n) {b : Nat}
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hx : 0<x) (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t)
    (heq : d=p*(r*(s*(t*x)))) (hn : d≤n)
    (hb : 0<b) (hc : modulus d∣b*spanFee p r s t x)
    (hh : a (d-1)^2<4*modulus d) :
    a (r*(s*x))<4*b := by
  have hf := span_fee_positive (by omega : 0<p) (by omega : 0<r) (by omega : 0<s)
    (by omega : 0<t) hx
  have hu := Nat.le_of_dvd (Nat.mul_pos hb hf) hc
  have hv := Nat.lt_of_le_of_lt (h.span_fee_high hp hr hs ht hx hl hi hj hk heq hn)
    (Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_left _ hu))
  rw [←Nat.mul_assoc 4] at hv
  exact Nat.lt_of_mul_lt_mul_right hv

end A211384Rounding
#print axioms A211384Rounding.span_bucket_cost_pos
#print axioms A211384Rounding.SpanBucket.all
#print axioms A211384Rounding.span_fee_positive
#print axioms A211384Rounding.Prior.span_bucket_bound
