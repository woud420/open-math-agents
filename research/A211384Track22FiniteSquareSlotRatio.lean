import A211384Track22FiniteSquareSlotLower

/-!
# A quadratic obstruction even with just one slot

If the relative difference between mU and jR is at most 1/(Y+2),
the jump exceeds a full square. Here m is the greedy top multiplier,
U the base quotient, j the slot count and R the quotient at the peak.
-/
namespace A211384Rounding

variable {p q z g t x y h s k r m j d u : ℕ}

private theorem remainder_factor (hy : 20≤y) (hs : s+3≤y-1)
    (ha : g*(y+2)≤t*(y+2+s)) :
    g*(y+2)≤2*t*(y-1) ∧ g*(y+2)-t*(y-1)≤(s+3)*t := by
  have hu := Nat.mul_le_mul_left t hs
  have hh := Nat.mul_le_mul_left t (Nat.sub_add_cancel (by omega : 1≤y)).le
  have he := Nat.mul_le_mul_left t (Nat.sub_add_cancel (by omega : 1≤y)).ge
  constructor
  · linarith
  exact Nat.sub_le_of_le_add (by linarith)

private theorem remainder_price (_ht : 0<t) (hy : 20≤y) (hs : s+3≤y-1)
    (ha : g*(y+2)≤t*(y+2+s))
    (hh : g*(y+2)≤2*t*(y-1) →
      4*t*g*(y+2)^2 < (g*(y+2)-t*(y-1))*h*x) :
    4*g*(y+2)^2<(s+3)*h*x := by
  obtain ⟨h₁,h₂⟩ := remainder_factor hy hs ha
  have := hh h₁
  have := Nat.mul_le_mul_right (h*x) h₂
  apply Nat.lt_of_mul_lt_mul_left (a:=t)
  linarith

theorem Crossing.ratio_exact (hc : Crossing p q z) :
    G p q z*Q p (q*z)=H p q z*Q p z := by
  have hp := hc.hp
  have hq := hc.hq
  have hz := hc.hz
  rw [←delete_quot hp hq (by omega),←Nat.mul_assoc,Nat.mul_comm (G ..),G,deleted,residual_mul,
    Nat.mul_comm]

theorem Crossing.ratio_slots (hc : Crossing p q z)
    (ht : multiplier (p*q*z)*Q p z*k≤slots p q z*Q p (q*z)*s) :
    G p q z*k≤T p q z*s := by
  have hp := hc.hp
  have hq := hc.hq
  have hz := hc.hz
  apply Nat.le_of_mul_le_mul_right _ (q_pos (by omega : 0<p)
    (Nat.mul_pos (by omega : 0<q) (by omega : 0<z)))
  rw [Nat.mul_right_comm,hc.ratio_exact,←top_multiplier hp hq hz]
  change _≤slots p q z*C p q z*s*Q p (q*z)
  have := Nat.mul_le_mul_left (C p q z) ht
  linarith

theorem Peak.remainder_cost (hp : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hb : s+3≤a (z-1)-1)
    (hi : multiplier (p*q*z)*Q p z*(a (z-1)+2)≤slots p q z*Q p (q*z)*(a (z-1)+2+s)) :
    4*Q p z*(a (z-1)+2)^2<(s+3)*Q p (q*z)*modulus z := by
  have hc := hp.crossing (by omega)
  have hw := step_base_size (by omega : 26≤z)
  have ht : 0<T p q z := by have := hc.gpos;have := hc.joint_half;omega
  have hh := remainder_price ht (by omega) hb (hc.ratio_slots hi)
    (fun ha=>hp.all_exact_price hz hs hf ha)
  have hu := Nat.mul_lt_mul_of_pos_right hh (q_pos (by have := hc.hp;omega : 0<p)
    (Nat.mul_pos (by have := hc.hq;omega : 0<q) (by omega : 0<z)))
  rw [←(hp.step_resets (by omega) (by omega) hs hf).1]
  have hd := Nat.mul_le_mul_right (4*(a (z-1)+2)^2) hc.ratio_exact.ge
  apply Nat.lt_of_mul_lt_mul_left (a:=H p q z)
  linarith

end A211384Rounding
#print axioms A211384Rounding.Peak.remainder_cost
