import A211384Track22RecoverPulseFind

/-!
# Exact recovery tests at every fixed index, with arbitrarily large quotient gains
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem surge_gain (hi : 1 < i) (hc : surge i (c*a i) p) :
    c * Q p (i-1) < Q p i := by
  unfold surge at hc
  have he := Nat.le_mul_of_pos_right (Q p (i-1)) (positive (by omega : 0 < i-1))
  rw [quot] at he
  have ht := (Nat.mul_le_mul_left (c*a i) he).trans_lt hc
  rw [Nat.mul_right_comm c] at ht
  exact Nat.lt_of_mul_lt_mul_right (by rw [quot];exact ht :
    c * Q p (i-1) * a i < Q p i * a i)

theorem step_read (hi : 1 < i) (hp : 0 < p) (hc : ¬costly i (a i) p) :
    a (p*i-1)/Q p i = a i-1 := by
  have hq := q_pos hp (by omega : 0 < i)
  have hv := Nat.mul_pos hp (by omega : 0 < i)
  have ht := gap (Nat.sub_le (p*i) 1)
  have hs := positive (by omega : 0 < i)
  unfold costly at hc
  have hh := lt_of_not_ge hc
  rw [Nat.mul_comm (a i)] at hh
  have he := Nat.lt_of_mul_lt_mul_right
    (show (a (p*i)-a (p*i-1))*a i < Q p i*a i by rw [quot];exact hh)
  have hu := (Nat.div_lt_iff_lt_mul hq).mpr (show a (p*i-1) < a i*Q p i by
    rw [Nat.mul_comm (a i),quot];omega)
  have hl := (Nat.le_div_iff_mul_le hq).mpr (show (a i-1)*Q p i ≤ a (p*i-1) by
    rw [Nat.mul_comm,Nat.mul_sub,Nat.mul_one,quot];omega)
  omega

theorem late_gain_read (hi : 1 < i) (c d : ℕ) :
    ∃ p, d < p ∧ c * Q p (i-1) < Q p i ∧
      a (p*i-1)/Q p i = a i-1 := by
  obtain ⟨p,hp,hs,hc⟩ := surge_small hi (positive (by omega : 0 < i)) (c*a i) d
  exact ⟨p,hp,surge_gain hi hs,step_read hi (by omega) hc⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.surge_gain
#print axioms A211384Rounding.LastFall.step_read
#print axioms A211384Rounding.LastFall.late_gain_read
