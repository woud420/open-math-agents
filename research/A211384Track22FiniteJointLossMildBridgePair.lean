import A211384Track22FiniteJointLossMildBridge

/-!
# Any pair of odd shifts separated by a low center within one doubling is excluded
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_bridge_power {K Y A : Nat} (hy : 1296≤Y) (hd : K*Y<6*A)
    (he : A^2≤K^3) (hh : K^2≤Y^3) : False := by
  have h₁ : Y^2<36*K := by
    apply Nat.lt_of_mul_lt_mul_left _ (a:=K^2)
    rw [←Nat.mul_pow]
    exact lt_of_lt_of_le (Nat.pow_lt_pow_left hd (by decide))
      (le_trans (le_of_eq (by rw [Nat.mul_pow])) (le_trans (Nat.mul_le_mul_left _ he)
        (le_of_eq (by ring))))
  have h₂ := Nat.pow_lt_pow_left h₁ (by decide : 2≠0)
  rw [Nat.mul_pow, ←pow_mul,show 2*2=3+1 by decide,pow_succ] at h₂
  exact Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul hy hh) (le_of_eq (Nat.mul_comm ..))) h₂

theorem Peak.joint_bridge_pair (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6)
    (hr : JointOrbitPoint z r) (hs' : JointOrbitPoint z s) (ht : JointOrbitPoint z t)
    (he : JointBridge q z r s) (hg : JointBridge q z s t) (hl : r≤2*t) : False := by
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  have hy := le_trans (by decide +kernel : 1296≤a 53) (term_mono (by omega : 53≤z-1))
  have ha := joint_mild_gap_large h₀
  have hk := le_trans (Nat.le_mul_of_pos_left (Q 2 z^2)
    (Nat.pow_pos (by omega : 0<a (Nat.sqrt z)) (n:=3))) (h.joint_orbit_power hz hs hf hh ho hc).le
  exact joint_bridge_power hy hd
    (h.joint_bridge_bound hz hr hs' ht he hg hl) hk

end A211384Rounding
#print axioms A211384Rounding.joint_bridge_power
#print axioms A211384Rounding.Peak.joint_bridge_pair
