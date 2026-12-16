import A211384ShortAnyJump
import A211384ShortSquareAll
import A211384GrowthTripleMonotone

/-!
# A compulsory factorization of the recovered quotient at every dilation
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace AnyJump
variable {p m k V R j : ℕ}

/-- Separate the contribution at m from the quotient at k*m. -/
theorem split_recovered (hp : p.Prime) (hd : 3 ≤ p*m) (hk : 0 < k)
    (ha : a (p*m)=R*M (p*m)) (hv : mult k (p*m)=V) (j : ℕ) :
    ∃ b : ℕ, lowerTerms p m k V R j = missing (mult k m) (V*R) * b ∧
      mult p (k*m) = missing (V*R) (mult k m) * b := by
  have hm := Nat.pos_of_mul_pos_left (by omega : 0<p*m)
  have hu := hk.trans_le (mult_lower hm k)
  have he : mult k m * mult p (k*m) = V*R*lowerTerms p m k V R j := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hm)
    rw [mul_comm (mult k m),mul_assoc,←mult_eq k m,←mult_eq p,
      mul_left_comm p k, mult_eq k (p*m),hv,mult_eq p m,jump_eq hp hd hk ha hv j]
    ring
  obtain ⟨b,hb⟩ := (lift_iff hu).mp (show mult k m ∣ V*R*lowerTerms p m k V R j by
    rw [←he];exact dvd_mul_right ..)
  refine ⟨b,hb,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hu
  rw [he,hb,←mul_assoc,←mul_assoc]
  have hx : (mult k m).gcd (V*R) * missing (mult k m) (V*R) = mult k m :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hy : (mult k m).gcd (V*R) * missing (V*R) (mult k m) = V*R := by
    rw [Nat.gcd_comm];exact Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  conv_lhs => lhs;lhs;rw [←hy]
  conv_rhs => lhs;lhs;rw [←hx]
  ring

end AnyJump

end A211384Short
#print axioms A211384Short.AnyJump.split_recovered
