import A211384TripleSplitPrime

/-!
# Exact factorization of the three recovered quotients
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple
open A211384GrowthTriple

variable {p q r : ℕ}

def excess (p q r : ℕ) := missing ((a (p*q)).gcd (a (p*r))) (a (q*r))

/-- Passing from the two pair terms to their gcd costs the lcm of the two
opposite rows. -/
theorem complement {x y z s t : ℕ} (hz : 0<z)
    (hs : s*x=z) (ht : t*y=z) : s.lcm t*x.gcd y=z := by
  have hs' := Nat.pos_of_mul_pos_right (hs.symm ▸ hz : 0<s*x)
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left t hs')
  rw [←mul_assoc,Nat.gcd_mul_lcm,←Nat.gcd_mul_left]
  rw [mul_assoc s t x,mul_left_comm s t x,hs,mul_assoc s t y,ht,←Nat.gcd_mul_right,Nat.gcd_comm]

theorem exact_product (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1)) (i : ℕ) :
    lowerTerms p (q*r) i = cost p q r * cost p r q * excess p q r := by
  let X := lowerTerms p (q*r) i
  let Y := lowerTerms q (p*r) 0
  let Z := lowerTerms r (p*q) 0
  have hn := eight hp hq hr
  have hx : X*a (q*r) = M (p*q*r) := by
    rw [mul_assoc p q r] at hn hv hw ⊢
    rw [mul_comm X,lower_exact hp hn hv hw i]
  have hy : Y*a (p*r) = M (p*q*r) := by
    rw [mul_comm p q,mul_assoc q p] at hn hv hw ⊢
    rw [mul_comm Y,lower_exact hq hn hv hw 0]
  have hz : Z*a (p*q) = M (p*q*r) := by
    rw [mul_comm (p*q) r] at hn hv hw ⊢
    rw [mul_comm Z,lower_exact hr hn hv hw 0]
  have hm := modulus_pos (by omega : 3 ≤ p*q*r)
  have hc := complement hm hz hy
  have h₁ : X.gcd Y=cost p q r := gcd_rows hp hq hr hv hw i 0
  have h₂ : X.gcd Z=cost p r q := by
    rw [mul_right_comm p q r] at hv hw
    rw [←gcd_rows hp hr hq hv hw i 0,mul_comm r q]
  have h₃ := cost_coprime hp hq hr
  rw [←h₁,←h₂] at h₃ ⊢
  change X=_
  have h₄ := Nat.pos_of_mul_pos_right (hx.symm ▸ hm : 0<X*a (q*r))
  have ht : X.gcd (Z.lcm Y) = X.gcd Y * X.gcd Z := by
    apply Nat.dvd_antisymm
    · rw [Nat.lcm_comm]
      exact (Nat.dvd_gcd (Nat.gcd_dvd_left ..)
        ((Nat.gcd_dvd_right ..).trans (Nat.lcm_dvd_mul Y Z))).trans
        (show X.gcd (Y*Z) ∣ X.gcd Y * X.gcd Z from gcd_mul_dvd_mul_gcd X Y Z)
    exact h₃.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans (Nat.dvd_lcm_right ..)))
      (Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans (Nat.dvd_lcm_left ..)))
  rw [←ht]
  have he : excess p q r=missing X (Z.lcm Y) := by
    let w := (a (p*q)).gcd (a (p*r))
    have hd : 0<Z.lcm Y := Nat.pos_of_mul_pos_right (hc.symm ▸ hm : 0<Z.lcm Y*w)
    have hd' : 0<w := Nat.pos_of_mul_pos_left (hc.symm ▸ hm : 0<Z.lcm Y*w)
    suffices ∀ b : ℕ, w∣a (q*r)*b ↔ X∣Z.lcm Y*b by
      unfold excess
      exact Nat.dvd_antisymm ((lift_iff hd').mp ((this _).mpr ((lift_iff h₄).mpr (dvd_refl _))))
        ((lift_iff h₄).mp ((this _).mp ((lift_iff hd').mpr (dvd_refl _))))
    intro b
    rw [←Nat.mul_dvd_mul_iff_left hd,←mul_assoc,hc,←hx,mul_comm (Z.lcm Y) (a (q*r)),
      mul_comm X, mul_assoc (a (q*r)),Nat.mul_dvd_mul_iff_left (pos _ (Nat.mul_pos hq.pos hr.pos))]
  rw [he]
  exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm

end Triple

end A211384Short
#print axioms A211384Short.Triple.complement
#print axioms A211384Short.Triple.exact_product
