import A211384Track22FiniteJointLossMonotone

/-!
# An absent prime at the top is absent from every eligible quotient below
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_sparse (h : Peak p q z) (ht : IsPrime t)
    (he : ¬OriginRise p q z t) (hr : IsPrime r) (hx : 1<x)
    (hd : x∣u) (ho : r≠2 ∨ ¬2∣u/x)
    (hn : r*u<p*q*z) (hv : r*u∣p*q*z) (ha : t∣Q r x) :
    t∣Q r u := by
  have hu := Nat.pos_of_dvd_of_pos hv (Nat.mul_pos
    (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
      (Nat.zero_lt_of_lt h.pair.right.large)) (Nat.zero_lt_of_lt h.base))
  have hu' := Nat.pos_of_mul_pos_left hu
  have hw := Nat.div_pos (Nat.le_of_dvd hu' hd) (Nat.zero_lt_of_lt hx)
  have hl := h.joint_no_rise_step ht he hr hx hw ho
    (by rwa [Nat.div_mul_cancel hd]) (by rwa [Nat.div_mul_cancel hd])
  rw [Nat.div_mul_cancel hd] at hl
  have hr' := Nat.zero_lt_of_lt hr.large
  exact ((prime_iff.mp ht).dvd_iff_one_le_factorization (q_pos hr' hu').ne').mpr
    (le_trans (((prime_iff.mp ht).dvd_iff_one_le_factorization
      (q_pos hr' (Nat.zero_lt_of_lt hx)).ne').mp ha) hl)

def JointSilent (t n r : Nat) :=
  ∀ x, 1<x → r*x∣n → (r≠2 ∨ ¬2∣n/(r*x)) → ¬t∣Q r x

theorem Peak.joint_silent (h : Peak p q z) (ht : IsPrime t)
    (he : ¬OriginRise p q z t) (hr : IsPrime r) (hrx : r*u=i)
    (hn : i<p*q*z) (hv : i∣p*q*z) (ha : ¬t∣Q r u) :
    JointSilent t i r := by
  subst i
  intro x hx hd ho hh
  have hd' := Nat.dvd_of_mul_dvd_mul_left (Nat.zero_lt_of_lt hr.large) hd
  have ho' : r≠2 ∨ ¬2∣u/x := by
    rw [Nat.mul_div_mul_left _ _ (Nat.zero_lt_of_lt hr.large)] at ho
    exact ho
  exact ha (h.joint_sparse ht he hr hx hd' ho' hn hv hh)

theorem JointSilent.mult (h : JointSilent t n r) (hr : IsPrime r)
    (hx : 1<x) (hd : r*x∣n) (ho : r≠2 ∨ ¬2∣n/(r*x)) :
    ¬t∣multiplier (r*x) := by
  have hl := lt_index hr.large (Nat.zero_lt_of_lt hx)
  exact fun hh=>h x hx hd ho ((multiplier_deletions (by omega : 1<r*x)).mp hh r x hr rfl)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_sparse
#print axioms A211384Rounding.Peak.joint_silent
#print axioms A211384Rounding.JointSilent.mult
