import A211384Track22FiniteJointLossLength

/-!
# A quantitative bound for the divisor count in terms of the preceding index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointLog (z : Nat) := (z-1).log2
def jointBits (z : Nat) := (jointLog z).log2+1

theorem joint_bits_lower (hz : 1<z) (hh : 40≤jointBits z) :
    0<jointLog z ∧ 2^(jointBits z-1)≤jointLog z ∧ z≤2^(jointLog z+1) ∧
      z.log2+1≤2^(jointBits z+1) := by
  have hl : 0<jointLog z := by
    by_contra! ht
    rw [jointBits,show jointLog z=0 by omega,show Nat.log2 0=0 by decide] at hh
    omega
  have hm := Nat.lt_log2_self (n:=z-1)
  have hu : z≤2^(jointLog z+1) := by unfold jointLog;omega
  refine ⟨hl,by rw [jointBits,Nat.add_sub_cancel];exact Nat.log2_self_le hl.ne',hu,?_⟩
  have hv := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (le_trans (Nat.log2_self_le (by omega : z≠0)) hu)
  have ht : jointLog z<2^jointBits z := Nat.lt_log2_self
  rw [Nat.pow_succ]
  omega

theorem joint_bits_square {h : Nat} (hh : 40≤h) : (h+1)^2≤2^(h/2) := by
  have hv : ∀ i : Nat, 20≤ i → (2*i+2)^2≤2^i := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [Nat.pow_succ 2];nlinarith [Nat.mul_le_mul hi hi]
  exact le_trans (Nat.pow_le_pow_left (by omega : h+1≤2*(h/2)+2) _) (hv _ (by omega))

theorem joint_bits_small {h : Nat} (hh : 40≤h) :
    (h+1)*(h/4*2^(h/4))≤2^(h-1) := by
  rw [←Nat.mul_assoc]
  have ht : (h+1)*(h/4)≤2^(h/2) := by
    apply le_trans _ (joint_bits_square hh)
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_left _ (by omega)
  apply le_trans (Nat.mul_le_mul_right _ ht)
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem joint_width (hz : 1<z) (hh : 40≤jointBits z) :
    jointBits z*spanWidth z≤15*jointLog z := by
  let h := jointBits z
  let l := jointLog z
  obtain ⟨hl,ha,hb,hc⟩ := joint_bits_lower hz hh
  have ht : 2^(spanWidth z*(h/4))≤2^(3*l) := by
    rw [Nat.pow_mul]
    have hd := (Finset.card_pos.mpr (show z.divisors.Nonempty from
      ⟨_,Nat.mem_divisors_self _ (by omega : z≠0)⟩)).ne'
    apply le_trans (Nat.pow_le_pow_left (Nat.log2_self_le hd) _)
    apply le_trans (span_tau_price (by omega : 0<z) (h/4))
    apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hc _) hb)
    rw [←Nat.pow_mul,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide)
      (by have := le_trans (joint_bits_small hh) ha;unfold h l;omega)
  have hx := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ht
  apply le_trans (Nat.mul_le_mul_right _ (show jointBits z≤5*(h/4) by unfold h;omega))
  rw [Nat.mul_assoc,Nat.mul_comm (h/4)]
  exact le_trans (Nat.mul_le_mul_left 5 hx) (by unfold l;omega)

end A211384Rounding
#print axioms A211384Rounding.joint_bits_lower
#print axioms A211384Rounding.joint_bits_square
#print axioms A211384Rounding.joint_bits_small
#print axioms A211384Rounding.joint_width
