import A211384Track22FiniteGreedyOriginSquareSpill
import A211384Track22FiniteJointLossLift

/-!
# An individual prime power at an earlier cell forces both complementary divisors into a short range
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originCeiling (p s : Nat) := ((2*p+1)^s)^2
def originSpan (p s : Nat) := 2*s*((2*p+1).log2+1)

theorem origin_ceiling_le (p s : Nat) :
    originCeiling p s≤2^originSpan p s := by
  apply le_trans (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n:=2*p+1))) s) 2)
  rw [←Nat.pow_mul,←Nat.pow_mul,originSpan]
  have he : ((2*p+1).log2+1)*(s*2)=2*s*((2*p+1).log2+1) := by ring
  rw [he]

theorem origin_raw_term (hp : 1<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) :
    cornerRaw p q z i j∣tieAt p z i := by
  have h₀ := positive (Nat.mul_pos (by omega : 0<p) hi.1)
  have h₁ := positive (Nat.mul_pos hq hj.1)
  have h₂ := Nat.mul_pos hq hz
  rw [tieAt,←residual_scale h₀ (positive h₂)]
  exact corner_restrict (Nat.mul_pos h₀ h₁) (Nat.mul_pos h₀ (positive h₂))
    (Nat.mul_dvd_mul_left _ (divides (Nat.mul_dvd_mul_left _ hj.2.2)))
    (Nat.mul_dvd_mul_left _ (by rw [Nat.mul_assoc p q];exact in_modulus hp h₂))

theorem Prior.origin_power_ceiling (h : Prior n) (hp : IsPrime p) (hq : 0<q)
    (hz : 1<z) (hn : z≤n) (hc : ¬Nat.Prime z)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hd : x∣cornerRaw p q z i j) (hx : a (z-1)<x^s) :
    z/i<originCeiling p s := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz' := Nat.zero_lt_of_lt hz
  by_contra! he
  have hv := Nat.mul_le_mul_right i he
  rw [hi.complement.2.2] at hv
  have hd' : x∣originTerm p z 1 i := by
    apply Nat.dvd_trans (Nat.dvd_trans hd (origin_raw_term hp.large hq hz' hi hj))
    simpa [originTerm] using (residual_spec (v:=1) (tie_at_pos hp' hi.1 (x:=z))).mp (Nat.dvd_refl _)
  exact Nat.not_lt_of_ge (le_trans (Nat.pow_le_pow_left
    (Nat.le_of_dvd (origin_term_pos hp' hi.1) hd') _) (h.origin_distant hp hz hn hc hi hv _)) hx

end A211384Rounding
#print axioms A211384Rounding.origin_ceiling_le
#print axioms A211384Rounding.origin_raw_term
#print axioms A211384Rounding.Prior.origin_power_ceiling
