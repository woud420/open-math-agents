import A211384Track22FiniteCofaceTailTotal

/-!
# Uniform growth of every selected coprime factor and the descent test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tail_total (h : Prior n) (hn : z≤n) (hz : 1<z) (hh : 16≤jointBits z)
    (hb : b≤2^(10*tailGoal z)) (hd : d≤z^tailGoal z) (hc : c≤z^tailGoal z) :
    tailTotal p q z b d c^2≤a (z-1) := by
  obtain ⟨hl,hu,_,hv⟩ := tail_width hz (by omega)
  have hi : 25000≤jointLog z := le_trans (by decide : 25000≤2^15)
    (le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 15≤jointBits z-1))
      (by rw [jointBits,Nat.add_sub_cancel];exact Nat.log2_self_le hl.ne'))
  have hr : jointBits z=Nat.log 2 (jointLog z)+1 := by rw [jointBits,Nat.log2_eq_log_two]
  have he := h.dilation_log (by omega : z-1<n)
    (show jointLog z=Nat.log 2 (z-1) from Nat.log2_eq_log_two) hr (by omega)
  apply (Nat.pow_le_pow_iff_left (show 352*jointBits z≠0 by omega)).mp
  apply le_trans _ he
  apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left
    (tail_total_bound hz hh hb hd hc) _) _)
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.mul_assoc 2 352]
  exact Nat.pow_le_pow_right (by decide) (tail_charge_count hu hv
    (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _) hi)

theorem Peak.tail_rate (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hc : ¬Nat.Prime z) (hu : 16≤jointBits z) (hd : 0<d) (hd' : d≤z^tailGoal z) :
    TailDouble p q z (Nat.lcmUpto (tailGoal z)) d (z^tailGoal z) (tailWeight z) (tailWeight z) := by
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  exact h.tail_double hz hs hf hh hc (Nat.lcmUpto_pos _) hd
    (h.before.tail_total (p:=p) (q:=q) hn h.base hu (tie_lcm_limit _) hd' le_rfl)

theorem Peak.tail_rate_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hu : 16≤jointBits z) (hd : 0<d) (hd' : d≤z^tailGoal z)
    (ht : ¬TailDouble p q z (Nat.lcmUpto (tailGoal z)) d (z^tailGoal z)
      (tailWeight z) (tailWeight z)) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc (fun hf=>ht (h.tail_rate hz hs hf hh hc hu hd hd'))

end A211384Rounding
#print axioms A211384Rounding.Prior.tail_total
#print axioms A211384Rounding.Peak.tail_rate
#print axioms A211384Rounding.Peak.tail_rate_descent
