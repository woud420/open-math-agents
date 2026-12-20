import A211384Track22FiniteJointLossWidth

/-!
# Every surviving complementary divisor has at most order log z divided by the square of log log z prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointDepthCost (p z : Nat) :=
  let v := jointBits z/8
  jointTiny p z (2*v) v*spanReserve p z 8

theorem joint_budget_pos (hp : 0<p) (hz : 0<z) : 0<jointDepthCost p z :=
  Nat.mul_pos (joint_tiny_pos hp hz) (span_reserve_pos hp hz _)

theorem Prior.joint_budget (h : Prior n) (hp : IsPrime p) (hs : SmallFour (p*z))
    (hz : 1<z) (hn : z≤n)
    (ht : 2*p+1≤2^k) (hk : 8*k≤2^(jointBits z/8)) :
    jointDepthCost p z^4≤a (z-1) := by
  let v := jointBits z/8
  have h₁ : (2*p+1)^(8*2^v)≤2^(2^(2*v)) := by
    apply le_trans (Nat.pow_le_pow_left ht _)
    rw [←Nat.pow_mul,two_mul v,Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [←Nat.mul_assoc,Nat.mul_comm k]
    exact Nat.mul_le_mul_right _ hk
  have h₂ := h.joint_tiny hp hs hz hn h₁
  have h₃ := h.span_reserve_strict hp hz hs hn 8
  by_contra! he
  have h₄ := Nat.pow_lt_pow_left he (by decide : 2≠0)
  change a (z-1)^2<((jointTiny p z (2*v) v*spanReserve p z 8)^4)^2 at h₄
  rw [←Nat.pow_mul,Nat.mul_pow,Nat.pow_two (a _)] at h₄
  exact Nat.not_lt_of_ge (Nat.mul_le_mul h₂ h₃) h₄

theorem joint_bits_tiny {h : Nat} (hh : 72≤h) (hv : v=h/8) :
    h*(v*2^(2*v)*2^v)≤2^(h-1) := by
  rw [←Nat.mul_assoc,←Nat.mul_assoc]
  have ht : h*v≤2^(h/2) := by
    apply le_trans _ (joint_bits_square (by omega : 40≤h))
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht))
  rw [←Nat.pow_add,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem joint_depth (hp : IsPrime p) (hz : 1<z) (hh : 72≤jointBits z)
    (ht : 2*p+1≤2^k) (hk : 0<k)
    (hi : i∈tieSupply p z (jointDepthCost p z*a z)) :
    jointBits z^2*jointLength (z/i)≤5000*k*jointLog z := by
  let v := jointBits z/8
  obtain ⟨hi,hl,hd,he⟩ := tie_supply_iff.mp hi
  have hz' : 0<z := by omega
  have hu := Nat.div_pos (Nat.le_of_dvd hz' hd) hi
  have hm : v*jointLength (z/i)≤v*2^(2*v)*2^v+(z/i).log2 := by
    refine joint_length_le hu fun r hr hv=>Nat.lt_of_not_ge fun hg=>he ?_
    exact Nat.dvd_trans (joint_tiny_dvd (Nat.zero_lt_of_lt hp.large) hz' hd hr hv hg)
      (Nat.mul_dvd_mul_right (Nat.dvd_mul_right ..) _)
  have hs : (z/i).log2≤k*(36*spanWidth z) := by
    have hx : z/i<spanLimit p z 8 := by
      apply span_reserve_fresh (Nat.zero_lt_of_lt hp.large) hz (by decide)
      exact tie_supply_iff.mpr ⟨hi,hl,hd,fun h=>he (Nat.dvd_trans h
        (Nat.mul_dvd_mul_right (Nat.dvd_mul_left ..) _))⟩
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [Nat.pow_mul]
    exact le_trans (Nat.log2_self_le hu.ne') (le_trans hx.le (Nat.pow_le_pow_left ht _))
  have h₀ := joint_width hz (by omega)
  have h₁ := Nat.mul_le_mul_left (jointBits z) hm
  rw [Nat.mul_add] at h₁
  have h₂ := le_trans (joint_bits_tiny hh (show v=jointBits z/8 from rfl))
    (joint_bits_lower hz (by omega)).2.1
  have h₃ := Nat.mul_le_mul_left (jointBits z) hs
  rw [Nat.mul_left_comm,Nat.mul_left_comm (jointBits z)] at h₃
  have h₄ := Nat.mul_le_mul_left k (Nat.mul_le_mul_left 36 h₀)
  have h₅ := Nat.le_mul_of_pos_left (jointLog z) hk
  rw [Nat.mul_left_comm k 36  (15*jointLog z),Nat.mul_left_comm k 15] at h₄
  apply le_trans (Nat.mul_le_mul_right _ (show jointBits z^2≤9*(jointBits z*v) by
    rw [Nat.pow_two,Nat.mul_left_comm 9]
    exact Nat.mul_le_mul_left _ (by unfold v;omega)))
  rw [Nat.mul_assoc 9,Nat.mul_assoc (jointBits z),Nat.mul_assoc 5000]
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_budget_pos
#print axioms A211384Rounding.Prior.joint_budget
#print axioms A211384Rounding.joint_bits_tiny
#print axioms A211384Rounding.joint_depth
