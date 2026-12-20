import A211384Track22FiniteReturnCases

/-!
# Two and three denominator primes per scale for high slots and one at smaller jumps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_diagonal (h : Peak p p z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hk : 0<k) (hp : ReturnRough p z k)
    (ht : (Q p z).primeFactors.card≤2*k) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have hv := (h.high_slot (by omega) hs hf hh).1
  have hi := h.pair.left.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt hi) (Nat.zero_lt_of_lt hi))
  have ha := h.step_resets (by omega) (by omega) hs hf
  have hl := h.equal_cube hz hs hf hh
  rw [←ha.1] at hl
  have hq := le_trans (h.interp_half (by omega) (by have := h.pair.odd;omega))
    (Nat.mul_le_mul h.loss.le (term_mono (show (z+1)/2≤z-1 by omega)))
  have hu := Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 36 hq)
  rw [Nat.pow_succ,←Nat.mul_assoc] at hu
  have hb : 36≤a (Nat.sqrt z) := by
    have : 36≤Nat.sqrt z := Nat.le_sqrt.mpr (by omega)
    have := above (by omega : 1<Nat.sqrt z)
    omega
  exact Nat.not_lt_of_ge ht (h.before.return_count h.pair.left hz hn hc ha.2.1 hp
    (Nat.dvd_refl _) (Nat.lt_of_mul_lt_mul_right hu) hk
    (le_trans (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_right (by omega) (by omega))))

theorem Peak.return_triple (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hk : 0<k) (hp : ReturnRough p z k)
    (hi : 3≤p) (ht : (Q p z).primeFactors.card≤3*k)
    (hm : 3*multiplier (p*q*z)≤a (Nat.sqrt z)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have hj := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (Nat.zero_lt_of_lt hj))
  have ha := h.step_resets (by omega) (by omega) hs hf
  have hl := (h.rung_product hz hs hf hh hi).2.1
  rw [show 9=3^2 by decide,←Nat.mul_pow] at hl
  apply Nat.not_lt_of_ge ht
  apply h.before.return_count h.pair.left hz hn hc ha.2.1 hp (Nat.dvd_refl _) hl hk
  rw [←Nat.pow_mul]
  exact le_trans (Nat.pow_le_pow_left hm _) (Nat.pow_le_pow_right
    (positive (Nat.sqrt_pos.mpr (by omega))) (by omega))

theorem Peak.return_small_rough (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hi : p≤q) (hj : a (p*q)≤Q p z)
    (hh : modulus z≤8*a (z-1)) (hk : 2≤k) (hp : ReturnRough q z k)
    (ht : (Q q z).primeFactors.card≤k) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨ha,_,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  have hl : a (z-1)<2*Q q z := Nat.lt_of_not_ge fun hl=>Nat.not_lt_of_ge hh
    (by rw [←ha];exact h.return_pair hz hs hf hi hj hl)
  have hr : 4≤Nat.sqrt z := Nat.le_sqrt.mpr (by omega)
  have := above (by omega : 1<Nat.sqrt z)
  exact Nat.not_lt_of_ge ht
    (h.before.return_count_simple h.pair.right hz hn hc hb hp (Nat.dvd_refl _) hl hk
      (by rw [show 2^2=4 by decide];omega))

end A211384Rounding
#print axioms A211384Rounding.Peak.return_diagonal
#print axioms A211384Rounding.Peak.return_triple
#print axioms A211384Rounding.Peak.return_small_rough
