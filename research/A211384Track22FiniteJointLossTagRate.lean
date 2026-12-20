import A211384Track22FiniteJointLossTagPoly

/-!
# A growing threshold for all three powers after a superpolynomial charge
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointTagLog (z : Nat) := (jointTwinRest (z/15)).log2
def jointTagBits (z : Nat) := (jointTagLog z).log2+1
def jointTagGoal (z : Nat) := jointTagLog z/(100000*jointTagBits z)

theorem joint_tag_log (hz : 15000≤z) (hh : 12≤jointTagBits z) :
    1≤jointTagLog z ∧ z.log2+1≤5*jointTagLog z := by
  have hl : 10≤jointTagLog z := by
    by_contra! h
    have he := Nat.log2_self_le (n:=jointTagLog z)
    unfold jointTagBits at hh
    by_cases hs : jointTagLog z=0
    · rw [hs,show Nat.log2 0=0 by decide] at hh
      omega
    have ht := le_trans (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : 4≤(jointTagLog z).log2)) (he hs)
    omega
  have hu := (joint_twin_rest_cube hz).1
  have hv : jointTwinRest (z/15)<2^(jointTagLog z+1) := Nat.lt_log2_self
  have ht := le_trans hu (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hv.le) _)
  rw [←Nat.pow_succ',←Nat.pow_mul] at ht
  have hs := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (le_trans (Nat.log2_self_le (by omega : z≠0)) ht)
  omega

theorem joint_tag_price (hz : 15000≤z) (hh : 12≤jointTagBits z)
    (hb : b≤2^(10*w)) (hd : d≤z^w) :
    jointTagBill z b d^2*2^(10*w*jointLength z) ≤ 2^(280*w*jointTagLog z) := by
  have h₀ := (joint_tag_log hz hh).2
  have hu : z≤2^(5*jointTagLog z) := le_trans
    (show z≤2^(z.log2+1) from Nat.lt_log2_self.le)
    (Nat.pow_le_pow_right (by decide) h₀)
  have hv : jointLength z≤5*jointTagLog z :=
    le_trans (joint_length_log (by omega)) (by omega)
  have h₁ := le_trans hd (Nat.pow_le_pow_left hu _)
  have h₂ := le_trans (Nat.pow_le_pow_left hb (z.log2+1))
    (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) h₀)
  have h₃ := le_trans (Nat.pow_le_pow_left hb z.log2)
    (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (le_trans (Nat.le_succ _) h₀))
  have h₄ := Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left (10*w) hv)
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left
    (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃) 2) h₄)
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add,←Nat.pow_mul,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.zero_le (w*jointTagLog z)])

end A211384Rounding
#print axioms A211384Rounding.joint_tag_log
#print axioms A211384Rounding.joint_tag_price
