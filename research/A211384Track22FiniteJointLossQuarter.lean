import A211384Track22FiniteJointLossMassive

/-!
# Every full prime block forces at least one quarter of its exponent onto the top or exchanges
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_quarter (h : Peak p q z) (hs : SmallFour z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hn : ¬p∣z/i)
    (ht : IsPrime t)
    (hd : t^(4*k+1)∣cornerRaw p q z i j) :
    JointPrincipal p q z i j t k 1 := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  have hr := corner_raw_need hp hq hz hi hj
  have hx := Nat.pos_of_dvd_of_pos hr (requirement_pos hp hq hz)
  have he : 1<t^(k+1) := Nat.one_lt_pow (by omega) ht.large
  have hu : t^(k+1)∣cornerRaw p q z i j :=
    Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) hd
  by_cases hm : t^(k+1)∣multiplier (p*q*z)
  · exact .inl hm
  have hv : t^(3*k+1)∣residual (cornerRaw p q z i j) (multiplier (p*q*z)) := by
    apply corner_split_power ht _ hm
    rw [Nat.mul_comm (multiplier _)]
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega))
      (Nat.dvd_trans hd ((residual_spec hx).mp (Nat.dvd_refl _)))
  refine .inr ⟨corner_edge hp hq hz hr hv,?_⟩
  by_cases hu' : OriginRise p q z (t^(k+1))
  · exact .inl hu'
  have hl := h.origin_disjoint hz hs hi hj he hu hu'
  exact .inr ⟨hl,(hi.sep hj hl).2.2,h.origin_transfer hs hi hj hl hn ht he hu'
    (Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) hv)⟩

def JointShift (p q z k b w c u v t n : Nat) :=
  ∃ i j x y, IsPrime t ∧ b<t^x ∧ w<t^y ∧
    CornerSupply p z b (t^x) i ∧ CornerSupply q z w (t^y) j ∧
    jointLength (z/i)≤jointLimit z k ∧
    JointMarked p q z c u v (t^n) i j ∧
    jointHigh z<t^((n-1)/4+1) ∧
    JointPrincipal p q z i j t ((n-1)/4) 1

theorem JointEligible.shift (he : JointEligible p q z k b w c u v t n)
    (h : Peak p q z) (hs : SmallFour z) :
    JointShift p q z k b w c u v t n := by
  obtain ⟨i,j,x,y,e,ht,hl,hx,hy,h₁,h₂,h₃,h₄,_,hi,hj,hm,_,_,h₆,_⟩ := he
  exact ⟨i,j,x,y,ht,h₁,h₂,hi,hj,hm,h₆,lt_of_lt_of_le h₃
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt ht.large) (by omega)),
    h.joint_quarter hs hi.1 hj.1 hi.2.2.1 ht
      (Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) (Nat.dvd_trans h₄ (residual_dvd ..)))⟩

theorem joint_large_quarter (ht : 0<t) (hn : 0<n) :
    t^n≤(t^((n-1)/4+1))^4 := by
  rw [←Nat.pow_mul]
  exact Nat.pow_le_pow_right ht (by omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_quarter
#print axioms A211384Rounding.JointEligible.shift
#print axioms A211384Rounding.joint_large_quarter
