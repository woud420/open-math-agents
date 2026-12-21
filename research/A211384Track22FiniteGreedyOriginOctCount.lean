import A211384Track22FiniteGreedyOriginOctCombine

/-!
# A new arithmetic condition on the number of short prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_oct_count (h : Peak p p z)
    (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hk : 0<k) (ht : ∀ r∈z.primeFactors,p^k<r)
    (hd : z.primeFactors.card=d) (hi : (originOctBand z (p^(k+1))).card=i) :
    2*((k+1)*(k*d))+3*(k*d+i)<d*(k*d+i) := by
  have hv := h.root_equal hz hs hf hh ht
  have ho : 3≤p := by have := h.pair.odd;have := h.pair.left.large;omega
  have hx := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hx
  have hw := Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_left _
    (Nat.le_trans (h.interp_half (by omega) ho)
      (Nat.mul_le_mul h.loss.le (term_mono (show (z+1)/2≤z-1 by omega)))))
  rw [Nat.pow_succ,←Nat.mul_assoc] at hw
  have hQ : a (z-1)^2≤36*Q p z := (Nat.lt_of_mul_lt_mul_right hw).le
  have h₁ := h.origin_oct_combine hz hs hf hh ht hd hi
  have hy := step_base_size (by omega : 26≤z)
  have hr : 36≤a z.sqrt := by
    have h₂ := (h.high_slot (by omega) hs hf hh).1
    have h₃ : 36≤z.sqrt := Nat.le_sqrt.mpr (by omega)
    have := above (by omega : 1<z.sqrt)
    omega
  have h₄ : (k+1)*(k*d)+(k*d+i)≤(d-2)*(k*d+i) := by
    apply le_trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left (k+1) (show k*d≤k*d+i by omega)) _)
    rw [←Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)

  apply (Nat.pow_lt_pow_iff_right (by omega : 1<a (z-1))).mp
  rw [Nat.pow_add,Nat.pow_mul,Nat.pow_mul _ 3,Nat.mul_add d,Nat.mul_comm d i]
  refine lt_of_lt_of_le ?_ h₁
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left hQ ((k+1)*(k*d)))
    (Nat.pow_lt_pow_left hx (by have := Nat.mul_pos hk (show 0<d by omega);omega))
    (Nat.pow_pos (by have := q_pos (by omega : 0<p) (by omega : 0<z);omega)))
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_mul_mul_comm,←Nat.pow_add,Nat.mul_pow,←Nat.pow_mul]
  apply le_trans (Nat.mul_le_mul_right _ (le_trans (Nat.pow_le_pow_left hr _)
    (Nat.pow_le_pow_right (by omega) h₄)))
  exact le_of_eq (by ring)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_oct_count
