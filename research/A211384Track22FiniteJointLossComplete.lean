import A211384Track22FiniteJointLossGrid

/-!
# The complete product of two prime supports consists of exceptional pairs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointEdges (p q z k c d w i j : Nat) :=
  ∀ r∈(z/i).primeFactors, ∀ s∈(z/j).primeFactors,
    r∈jointFront p z ∧ s∈jointFront q z ∧ w∣jointNet p q z c r s ∧
    (z<jointRow p q z c r^k ∧ r^d<jointRow p q z c r) ∧
    (z<jointRow q p z c s^k ∧ s^d<jointRow q p z c s) ∧
    r*s<jointNet p q z c r s^k

theorem joint_edges (hp : 0<p) (hq : 0<q) (hz : 1<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hw : 1<w) (he : w∣originJoint p q z (jointCost p q z k c d) i j) :
    JointEdges p q z k c d w i j := by
  intro r hr s hs
  have ht := (joint_cover hi hr).1
  have hu := (joint_cover hj hs).1
  have hd : ¬jointCell p q z r s∣jointCost p q z k c d := by
    intro hd
    have hv := Nat.dvd_trans he (joint_cover_net hp hq hi hj hr hs (Nat.dvd_refl _))
    have hl : jointNet p q z (jointCost p q z k c d) r s∣1 :=
      (residual_spec (joint_cell_pos hp hq ht hu)).mpr (by rwa [Nat.one_mul])
    exact (Nat.ne_of_gt hw) (Nat.eq_one_of_dvd_one (Nat.dvd_trans hv hl))
  have h₁ := joint_extra hp hq ht hu (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _) hd
  have h₂ := joint_extra hq hp hu ht (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left ..) _)
    (c:=jointCost p q z k c d) (by rwa [joint_cell_swap])
  exact ⟨h₁,h₂,Nat.dvd_trans he (joint_cover_net hp hq hi hj hr hs (joint_cost_dvd ..)),
    joint_grid hp hq hz h₁ h₂ hd⟩

def JointSupply (p q z k b c d : Nat) :=
  ∃ i j t n, IsPrime t ∧ 0<n ∧ b<t^n ∧ t^n∣cornerNew p q z i j ∧
    t^n∣residual (requirement p q z) c ∧
    CornerSupply p z b (t^n) i ∧ CornerSupply q z b (t^n) j ∧
    (p≠q → ¬p*i∣q*j ∧ ¬q*j∣p*i) ∧
    (Nat.lcm i j=z ∨ (Nat.lcm i j<z ∧ t^n∣residual (lossDiv p q (Nat.lcm i j)) c)) ∧
    JointEdges p q z k c d (t^n) i j

theorem joint_supply (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z) (hb : 3≤b)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (he : ¬originJoint p q z (jointCost p q z k c d) i j∣Nat.lcmUpto b) :
    JointSupply p q z k b c d := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' : 0<z := by omega
  obtain ⟨t,n,ht,hn,hw,hd⟩ := origin_prime (origin_joint_pos hp' hq' hi.1 hj.1) he
  have hl := Nat.dvd_trans hd (Nat.gcd_dvd_left ..)
  have hu := Nat.dvd_trans hd (Nat.gcd_dvd_right ..)
  have hv := corner_raw_need hp' hq' hz' hi hj
  have hr := requirement_pos hp' hq' hz'
  have hx := Nat.pos_of_dvd_of_pos hv hr
  have hg := Nat.dvd_trans hu (corner_charge hp' hq' hi.1 hj.1)
  have hh := Nat.dvd_trans hl (residual_dvd ..)
  refine ⟨i,j,t,n,ht,hn,hw,hu,Nat.dvd_trans hl (corner_restrict hx hr hv (joint_cost_dvd ..)),
    corner_supply hp hq hz' hi hj hb hw hh (Nat.dvd_trans hg (Nat.gcd_dvd_left ..)),
    corner_supply hq hp hz' hj hi hb hw (by rwa [corner_link_swap]) (Nat.dvd_trans hg
      (Nat.gcd_dvd_right ..)),fun hn=>corner_link_sep hp hq hz' hn hi.1 hj.1
      hi.2.2 hj.2.2 (by omega : 1<t^n) hh,?_,joint_edges hp' hq' hz hi hj (by omega) hd⟩
  have hm := Nat.lcm_dvd hi.2.2 hj.2.2
  rcases (Nat.le_of_dvd hz' hm).eq_or_lt with h|h
  · exact .inl h
  have hv' := Nat.lcm_pos hi.1 hj.1
  have ha := corner_earlier hp' hq' hi.1 hj.1 hv' h hm (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..)
  have hh' : 0<lossDiv p q (Nat.lcm i j) :=
    Nat.pos_of_dvd_of_pos (residual_dvd ..) (q_pos hp' hv')
  exact .inr ⟨h,Nat.dvd_trans hl (corner_restrict hx hh' ha (joint_cost_dvd ..))⟩

end A211384Rounding
#print axioms A211384Rounding.joint_edges
#print axioms A211384Rounding.joint_supply
