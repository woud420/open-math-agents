import A211384Track22FiniteCornerShared

/-!
# Two-sided prime power test with no lower bound on the slot count
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.corner_small_slots (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hb : 3≤b) (he : ¬CornerDouble p q z b) :
    requirement p q z∣(Nat.lcmUpto b)^(2*z.log2-1) ∧
    requirement p q z≤2^(10*b*(2*z.log2-1)) ∧
    slots p q z<2^(10*b*(2*z.log2-1)) ∧ multiplier (p*q*z)<2^(10*b*(2*z.log2-1)) := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hz' : 0<z := by omega
  have hc : CornerAll p q z (Nat.lcmUpto b) := by
    by_contra hn
    exact he (corner_double hp hq hz' hb hn)
  obtain ⟨_,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
  have hl := corner_all_cap hp hq hz' h₁ h₂ hc
  have hh := Nat.le_of_dvd (Nat.pow_pos (Nat.lcmUpto_pos b)) hl
  have hu := Nat.le_trans hh (Nat.pow_le_pow_left (tie_lcm_limit b) _)
  rw [←Nat.pow_mul] at hu
  exact ⟨hl,hu,Nat.le_trans (corner_slot_limit hp.large hq.large hz') hu,
    Nat.lt_of_lt_of_le (need_bigger (by have := hp.large;omega) (by have := hq.large;omega)
      hz' h.loss) hu⟩

theorem Peak.corner_test_slots (h : Peak p q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hb : 3≤b) (he : ¬CornerDouble p q z b)
    (hl : 2^(10*b*(2*z.log2-1))≤slots p q z) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent hz hc (fun hf=>Nat.not_lt_of_ge hl (h.corner_small_slots hz hs hf hb he).2.2.1)

end A211384Rounding
#print axioms A211384Rounding.Peak.corner_small_slots
#print axioms A211384Rounding.Peak.corner_test_slots
