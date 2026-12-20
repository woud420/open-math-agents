import A211384Track22FiniteJointLossMarked

/-!
# A prime larger than the main threshold or a square-root gain in the denominator
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_envelope (ht : IsPrime t) (hy : 0<y) (hb : b<t^x) (hw : w<t^y) :
    b<t ∨ b*w^2<(t^(x+y-1))^2 := by
  by_cases hh : b<t
  · exact .inl hh
  have hh' : 2≤x := by
    by_contra! he
    have hl := Nat.pow_le_pow_right (Nat.zero_lt_of_lt ht.large) (by omega : x≤1)
    rw [Nat.pow_one] at hl
    omega
  right
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hb
    (Nat.pow_lt_pow_left hw (by decide : 2≠0)))
  rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_mul]
  exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt ht.large) (by omega)

def JointEnvelope (p q z k b w c u v : Nat) :=
  ∃ i j t x y, IsPrime t ∧ 0<x ∧ 0<y ∧ b<t^x ∧ w<t^y ∧
    (b<t ∨ b*w^2<(t^(x+y-1))^2) ∧
    t^(x+y-1)∣residual (cornerRaw p q z i j) c ∧
    t^(x+y-1)∣residual (requirement p q z) c ∧
    CornerSupply p z b (t^x) i ∧ CornerSupply q z w (t^y) j ∧
    jointLength (z/i)≤jointLimit z k ∧
    (p≠q → ¬p*i∣q*j ∧ ¬q*j∣p*i) ∧
    (Nat.lcm i j=z ∨ (Nat.lcm i j<z ∧ t^(x+y-1)∣residual (lossDiv p q (Nat.lcm i j)) c)) ∧
    JointMarked p q z c u v (t^(x+y-1)) i j

theorem JointDual.envelope (hp : 0<p) (hq : 0<q)
    (h : JointDual p q z k b w (jointTax p q z c u v)) :
    JointEnvelope p q z k b w c u v := by
  obtain ⟨i,j,t,x,y,ht,hx,hy,h₁,h₂,hd,he,hi,hj,hm,hs,hl⟩ := h
  have hz := Nat.zero_lt_of_lt hi.1.2.1
  have hr := requirement_pos hp hq hz
  have hh := Nat.pos_of_dvd_of_pos (corner_raw_need hp hq hz hi.1 hj.1) hr
  have hu : c∣jointTax p q z c u v := Nat.dvd_mul_right ..
  refine ⟨i,j,t,x,y,ht,hx,hy,h₁,h₂,joint_envelope ht hy h₁ h₂,
    Nat.dvd_trans hd (corner_restrict hh hh (Nat.dvd_refl _) hu),
    Nat.dvd_trans he (corner_restrict hr hr (Nat.dvd_refl _) hu),hi,hj,hm,hs,?_,
    joint_marked hp hq hi.1 hj.1 (Nat.one_lt_pow (by omega) ht.large) hd⟩
  rcases hl with hl|⟨hl,hh'⟩
  · exact .inl hl
  have hv : 0<lossDiv p q (Nat.lcm i j) := Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (q_pos hp (Nat.lcm_pos hi.1.1 hj.1.1))
  exact .inr ⟨hl,Nat.dvd_trans hh' (corner_restrict hv hv (Nat.dvd_refl _) hu)⟩

def jointOther (z : Nat) := jointLog z/(30000*jointBits z)

theorem joint_other (hz : 1<z) (hh : 72≤jointBits z) :
    3≤jointOther z ∧ 30000*jointOther z*jointBits z≤jointLog z := by
  constructor
  · apply (Nat.le_div_iff_mul_le (by omega : 0<30000*jointBits z)).mpr
    have he : jointBits z≤2^(jointBits z/2) := by
      apply le_trans _ (joint_bits_square (by omega))
      exact le_trans (Nat.le_succ _) (Nat.le_self_pow (by decide) _)
    apply le_trans _ (joint_bits_lower hz (by omega)).2.1
    rw [←Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul (by decide : 3*30000≤2^17) he)
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mul_comm 30000,Nat.mul_assoc]
  exact Nat.div_mul_le_self ..

end A211384Rounding
#print axioms A211384Rounding.joint_envelope
#print axioms A211384Rounding.JointDual.envelope
#print axioms A211384Rounding.joint_other
