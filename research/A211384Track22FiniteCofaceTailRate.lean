import A211384Track22FiniteCofaceTailDouble

/-!
# A uniform weight for every selected deletion on both sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tailRate (z : Nat) := 2^(jointLog z/25000)
def tailGoal (z : Nat) := jointLog z/(1000000*jointBits z)
def tailWeight (z r : Nat) := tailRate z*r^tailGoal z

theorem tail_width (hz : 1<z) (hh : 12≤jointBits z) :
    0<jointLog z ∧ jointBits z≤jointLog z ∧
    z≤2^(2*jointLog z) ∧ jointBits z*z.primeFactors.card≤12*jointLog z := by
  have hu : 0<jointLog z := by
    by_contra! he
    rw [jointBits,show jointLog z=0 by omega,show Nat.log2 0=0 by decide] at hh
    omega
  have hv : 2^(jointBits z-1)≤jointLog z := by
    rw [jointBits,Nat.add_sub_cancel]; exact Nat.log2_self_le hu.ne'
  have hw := Nat.lt_two_pow_self (n:=jointBits z-1)
  have he : z≤2^(2*jointLog z) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega : jointLog z+1≤2*jointLog z))
    have := Nat.lt_log2_self (n:=z-1)
    unfold jointLog
    omega
  exact ⟨hu,by omega,he,fourth_count (by omega) (lt_of_le_of_lt he
    (Nat.pow_lt_pow_right (by decide : 1<2) (by omega))) hh hv⟩

theorem tail_charge_count (hu : j≤ i) (hh : j*n≤12*i)
    (hw : w*(1000000*j)≤ i) (ht : t*25000≤ i) (hi : 25000≤ i) :
    (1+2*i*(34*w)+2*t*n)*(704*j)≤ i^2 := by
  have ha : 1000000*(i*w*j)≤ i*i := by
    convert Nat.mul_le_mul_left i hw using 1
    ring
  have hb : 25000*(t*n*j)≤12*(i*i) := by
    convert Nat.mul_le_mul ht hh using 1 <;> ring
  have hc := Nat.mul_le_mul hi hu
  rw [show (1+2*i*(34*w)+2*t*n)*(704*j)=704*j+47872*(i*w*j)+1408*(t*n*j) by ring,Nat.pow_two]
  omega

end A211384Rounding
#print axioms A211384Rounding.tail_width
#print axioms A211384Rounding.tail_charge_count
