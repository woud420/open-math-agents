import A211384Track22FiniteSevenCluster

/-!
# A pointwise descent through the seventh prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.eight_or_cluster (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hm : p=q ∨ 2*multiplier (p*q*z)≤z) :
    EightFactors z ∨ SevenCluster z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  have ht := (h.high_slot hz hs hf hh).1
  by_contra! ho
  rcases hm with rfl|hm
  · have hu := (h.before.seven_exact_upper ht hn (h.equal_seven hz hs hf hh) ho.1 ho.2).2
    exact Nat.not_lt_of_ge hu (Nat.lt_of_lt_of_le (h.equal_cube (by omega) hs hf hh)
      (Nat.mul_le_mul_right _ (by omega)))
  have hu := (h.before.seven_exact_upper ht hn (h.slot_seven hz hs hf hh hm) ho.1 ho.2).2
  exact Nat.not_lt_of_ge hu (Nat.lt_of_lt_of_le (h.slot_cube hz hs hf hh)
    (Nat.mul_le_mul_right _ (by omega)))

theorem Peak.eight_root_charge (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ho : ¬EightFactors z) (hc : ¬SevenCluster z) : RootCharge z := by
  by_cases he : SevenFactors z
  · have hp := h.pair.left.large
    have hq := h.pair.right.large
    exact (h.before.seven_exact_upper (h.high_slot hz hs hf hh).1
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))) he ho hc).1
  exact h.seven_root_charge hz hs hf hh he

theorem Peak.eight_descent (h : Peak p q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (ho : ¬EightFactors z) (hl : ¬SevenCluster z) (hm : p=q ∨ 2*multiplier (p*q*z)≤z)
    (hj : 2*(slots p q z+1)≤a (z-1) →
      2*Q p (q*z)^2*modulus z≤multiplier (p*q*z)*Q p z^2*a (z-1)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent hz hc
  intro hf
  by_cases he : 2*(slots p q z+1)≤a (z-1)
  · have ht := h.origin_quadratic hz hs hf he
    rw [(h.step_resets (by omega) (by omega) hs hf).1] at ht
    exact Nat.not_lt_of_ge (hj he) ht
  exact Or.elim (h.eight_or_cluster hz hs hf (by omega) hm) ho hl

end A211384Rounding
#print axioms A211384Rounding.Peak.eight_or_cluster
#print axioms A211384Rounding.Peak.eight_root_charge
#print axioms A211384Rounding.Peak.eight_descent
