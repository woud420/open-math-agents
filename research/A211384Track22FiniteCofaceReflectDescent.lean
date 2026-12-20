import A211384Track22FiniteCofaceReflectEarlier

/-!
# Descent using a small exceptional factor and the earlier greedy recurrence
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.reflect_cost_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hr : IsPrime r) (hl : r<q) (hx : 1<x) (hd : z=r*x)
    (hn : x≤2^n) (hb : 0<b) (hc' : 0<c)
    (he : cofaceFree q z x*(c^n*b)≤a (z-1)) (hv : ReflectCost q r x b)
    (hm : ¬ReflectEarlier q r x c) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  subst z
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨ha,_,hw⟩ := h.step_resets (by omega) (by omega) hs hf
  have hg := h.reflect_lower_test hr hl.ne hx hw ha hb hv hn hc' hm
  have ht := positive (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.right.large)
    (Nat.zero_lt_of_lt hx))
  have hk := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_dvd_of_pos
    (residual_dvd (a (q*x)) (a (r*x))) ht) (Nat.mul_pos (Nat.pow_pos hc') hb)) hg
  have hy := h.modulus_square_high hz hs hf hh
  rw [←ha,Nat.pow_two] at hy
  have hi := lt_index hr.large (Nat.zero_lt_of_lt hx)
  have hm' := Nat.mul_le_mul (le_trans hk he) (term_mono (by omega : x≤r*x-1))
  rw [quot] at hm'
  exact Nat.not_le_of_lt hy (le_trans (term_mono (Nat.mul_le_mul_right x hl.le)) hm')

end A211384Rounding
#print axioms A211384Rounding.Peak.reflect_cost_descent
