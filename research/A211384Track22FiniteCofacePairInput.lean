import A211384Track22FiniteCofaceNet
import A211384Track22CofaceSurge

/-!
# Charging the part outside two fixed divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def pairBefore (r s x i : Nat) := Nat.lcm (a (r*x)) (faceTop r s x i)
def pairInput (r s x i : Nat) := residual (a (s*r*i)) (pairBefore r s x i)
def pairInputs (r s x n : Nat) := ∏ i ∈ facePrefix x n, pairInput r s x i

theorem pair_input_charge (hr : IsPrime r) (hs : IsPrime s) (hx : 0<x)
    (hi : CornerIndex x i) : pairInput r s x i ∣ multiplier (s*r*i) := by
  have hu := positive (Nat.mul_pos (Nat.mul_pos (Nat.zero_lt_of_lt hs.large)
    (Nat.zero_lt_of_lt hr.large)) hi.1)
  apply Nat.dvd_trans _ (face_credit_charge hr hs hx hi)
  exact corner_restrict hu hu (Nat.dvd_refl _) (Nat.lcm_dvd
    (Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ hi.2.2)) (Nat.dvd_lcm_left ..))
    (Nat.dvd_lcm_right ..))

theorem pair_input_mul (hr : 0<r) (hs : 0<s) (hx : 0<x) (hi : CornerIndex x i) :
    pairInput r s x i*pairBefore r s x i=pairBefore r s x (i+1) := by
  have hu := positive (Nat.mul_pos (Nat.mul_pos hs hr) hi.1)
  have htt : Nat.lcm (a (s*r*i)) (faceTop r s x i)=faceTop r s x (i+1) := by
    rw [←rise_residual_lcm hu,←face_output_eq hr hs hx hi,faceTop,←Nat.mul_assoc,
      (face_prefix_mul hr hs hx hi).2];rfl
  rw [pairInput,rise_residual_lcm hu,pairBefore,pairBefore,←htt]
  rw [←Nat.lcm_assoc,Nat.lcm_comm (a (s*r*i)),Nat.lcm_assoc]

end A211384Rounding
#print axioms A211384Rounding.pair_input_charge
#print axioms A211384Rounding.pair_input_mul
