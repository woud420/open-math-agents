import A211384Track22FiniteJointLossPair

/-!
# A fixed power bound on both shared row factors even after removing common divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_charge_square (h : Prior n) (hz : 1<z) (hn : z≤n)
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hk : k=202752) : jointCharge p q z k b^4≤a (Nat.sqrt z) := by
  obtain ⟨l,hl⟩ : ∃ l : Nat,l=25344 := ⟨25344,rfl⟩
  have ht := h.root_scale hz hn rfl rfl hj (Nat.le_refl _) hl
  have hu := le_trans (joint_charge_bound (p:=p) (q:=q) (k:=k) (b:=b)
    (by omega : 0<z)) (Nat.pow_le_pow_left ht 2)
  let j := l*2
  have he : k=4*j := by unfold j;omega
  have hv : jointCharge p q z k b^(4*j)≤a (Nat.sqrt z)^j := by
    rw [←he]
    rw [←Nat.pow_mul] at hu
    exact hu
  rw [Nat.pow_mul] at hv
  exact Nat.le_of_not_lt fun hh=>Nat.not_le_of_gt
    (Nat.pow_lt_pow_left hh (show j≠0 by unfold j;omega)) hv

theorem Peak.joint_pair (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hk : k=202752) (hb : 0<b) (ht : 16*b^4≤a (z-1)) :
    JointPair p q z k b := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos hp hq)
  have hx := joint_charge_square (p:=p) (q:=q) (b:=b) h.before h.base hn hj hk
  have hr := le_trans hx (term_mono (show Nat.sqrt z≤z-1 by have := Nat.sqrt_lt_self h.base;omega))
  apply h.joint_force hz hs hf hh hb
  by_contra! he
  have hv := Nat.pow_lt_pow_left he (by decide : 2≠0)
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.pow_two (a _)] at hv
  exact Nat.not_lt_of_ge (Nat.mul_le_mul ht hr) hv

theorem Peak.joint_pair_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hb : 0<b) (ht : 16*b^4≤a (z-1))
    (he : ¬JointPair p q z 202752 b) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>he (h.joint_pair hz hs hf hh hj rfl hb ht)

end A211384Rounding
#print axioms A211384Rounding.joint_charge_square
#print axioms A211384Rounding.Peak.joint_pair
#print axioms A211384Rounding.Peak.joint_pair_descent
