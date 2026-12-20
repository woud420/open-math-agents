import A211384Track22FiniteJointLossCarry

/-!
# A fixed prime is eligible up to all powers retained after previously charging it
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointEligible (p q z k b w c u v t n : Nat) :=
  ∃ i j x y e, IsPrime t ∧ 4*e+(x+y-1)≤n ∧ 0<x ∧ 0<y ∧ b<t^x ∧ w<t^y ∧
    jointHigh z<t^(e+1) ∧
    t^n∣residual (cornerRaw p q z i j) c ∧
    t^n∣residual (requirement p q z) c ∧
    CornerSupply p z b (t^x) i ∧ CornerSupply q z w (t^y) j ∧
    jointLength (z/i)≤jointLimit z k ∧
    (p≠q → ¬p*i∣q*j ∧ ¬q*j∣p*i) ∧
    (Nat.lcm i j=z ∨ (Nat.lcm i j<z ∧
      t^n∣residual (lossDiv p q (Nat.lcm i j)) c)) ∧
    JointMarked p q z c u v (t^n) i j ∧
    JointPrincipal p q z i j t e (x+y-1)


theorem JointObstruction.retain {a₀ : Nat} (hp : 0<p) (hq : 0<q)
    (hc : 0<c) (ha : 0<a₀)
    (h : JointObstruction p q z k b w (c*a₀) u v) :
    ∃ t n, IsPrime t ∧ a₀.factorization t<n ∧ JointEligible p q z k b w c u v t n := by
  obtain ⟨i,j,t,x,y,e,ht,hx,hy,h₁,h₂,h₃,h₄,h₅,hi,hj,hm,hn,hl,h₆,h₇⟩ := h
  have hz := Nat.zero_lt_of_lt hi.1.2.1
  have hr := requirement_pos hp hq hz
  have hh := Nat.pos_of_dvd_of_pos (corner_raw_need hp hq hz hi.1 hj.1) hr
  have ho : 0<4*e+(x+y-1) := by omega
  refine ⟨t,a₀.factorization t+(4*e+(x+y-1)),ht,by omega,
    i,j,x,y,e,ht,by omega,hx,hy,h₁,h₂,h₃,
    joint_carry hh hc ha ht ho h₄,joint_carry hr hc ha ht ho h₅,hi,hj,hm,hn,?_,
    joint_carry_marked hp hq hi.1 hj.1 hc ha ht ho h₆,h₇⟩
  rcases hl with hl|⟨hl,hv⟩
  · exact .inl hl
  exact .inr ⟨hl,joint_carry (loss_pos hp (Nat.lcm_pos hi.1.1 hj.1.1)) hc ha ht ho hv⟩

theorem JointEligible.prime (h : JointEligible p q z k b w c u v t n) : IsPrime t := by
  obtain ⟨_,_,_,_,_,ht,_⟩ := h
  exact ht

theorem JointEligible.pos (h : JointEligible p q z k b w c u v t n) : 0<n := by
  obtain ⟨_,_,_,_,_,_,hh,hx,hy,_⟩ := h
  omega

theorem JointEligible.dvd (h : JointEligible p q z k b w c u v t n) :
    t^n∣residual (requirement p q z) c := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hh,_⟩ := h
  exact hh

theorem JointEligible.large (h : JointEligible p q z k b w c u v t n) :
    jointHigh z<t^n := by
  obtain ⟨_,_,_,_,_,ht,hh,hx,hy,_,_,hg,_⟩ := h
  exact lt_of_lt_of_le hg (Nat.pow_le_pow_right (Nat.zero_lt_of_lt ht.large) (by omega))

end A211384Rounding
#print axioms A211384Rounding.JointObstruction.retain
#print axioms A211384Rounding.JointEligible.prime
#print axioms A211384Rounding.JointEligible.pos
#print axioms A211384Rounding.JointEligible.dvd
#print axioms A211384Rounding.JointEligible.large
