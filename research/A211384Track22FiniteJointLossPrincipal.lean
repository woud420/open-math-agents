import A211384Track22FiniteJointLossEscalate

/-!
# A single high prime power paid at the top or in all the shifted denominators
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_power_paid (hx : 0<x) (hc : 0<c) (ht : IsPrime t)
    (hd : t^w∣residual x (jointPay z c)) (hw : 0<w) :
    t^(4*jointExp t (jointHigh z)+w)∣residual x c := by
  have hy := joint_pay_pos (z:=z) hc
  have hh := (prime_iff.mp ht).pow_dvd_iff_le_factorization
    (Nat.pos_of_dvd_of_pos (residual_dvd _ _) hx).ne' |>.mp hd
  rw [joint_value_residual hx hy,jointPay,
    joint_value_mul (Nat.pow_pos (Nat.lcmUpto_pos _)) hc,joint_value_pow] at hh
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization
    (Nat.pos_of_dvd_of_pos (residual_dvd _ _) hx).ne',joint_value_residual hx hc]
  unfold jointExp
  omega

def JointPrincipal (p q z i j t e w : Nat) :=
  t^(e+1)∣multiplier (p*q*z) ∨
    (t^(3*e+w)∣lossDiv p q z ∧
      (OriginRise p q z (t^(e+1)) ∨
        (Nat.lcm i j=z ∧ Nat.Coprime (z/i) (z/j) ∧ OriginEdges p q z i j (t^(e+1)))))

theorem Peak.joint_principal (h : Peak p q z) (hs : SmallFour z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hn : ¬p∣z/i)
    (hw : 0<w) (hc : 0<c) (ht : IsPrime t)
    (hd : t^w∣residual (cornerRaw p q z i j) (jointPay z c)) :
    JointPrincipal p q z i j t (jointExp t (jointHigh z)) w := by
  let e := jointExp t (jointHigh z)
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  have hr := corner_raw_need hp hq hz hi hj
  have hx := Nat.pos_of_dvd_of_pos hr (requirement_pos hp hq hz)
  have he : 1<t^(e+1) := Nat.one_lt_pow (by omega) ht.large
  have hg := Nat.dvd_trans (joint_power_paid hx hc ht hd hw) (residual_dvd ..)
  have hu : t^(e+1)∣cornerRaw p q z i j :=
    Nat.dvd_trans (Nat.pow_dvd_pow _ (by unfold e;omega)) hg
  by_cases hm : t^(e+1)∣multiplier (p*q*z)
  · exact .inl hm
  have hv : t^(3*e+w)∣residual (cornerRaw p q z i j) (multiplier (p*q*z)) := by
    apply corner_split_power ht _ hm
    rw [Nat.mul_comm (multiplier _)]
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by unfold e;omega))
      (Nat.dvd_trans hg ((residual_spec hx).mp (Nat.dvd_refl _)))
  refine .inr ⟨corner_edge hp hq hz hr hv,?_⟩
  by_cases hu' : OriginRise p q z (t^(e+1))
  · exact .inl hu'
  have hl := h.origin_disjoint hz hs hi hj he hu hu'
  exact .inr ⟨hl,(hi.sep hj hl).2.2,h.origin_transfer hs hi hj hl hn ht he hu'
    (Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) hv)⟩

end A211384Rounding
#print axioms A211384Rounding.joint_power_paid
#print axioms A211384Rounding.Peak.joint_principal
