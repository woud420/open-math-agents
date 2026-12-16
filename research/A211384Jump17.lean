import A211384GrowthTripleDichotomy
import A211384GrowthTriplePair
import A211384GrowthTripleHighFloors

/-!
# A relative bound at the two shifted triples
The ratio B(x,y,z) is amount x y z / pairs x y z. A low double at p q r
forces a small product of two earlier ratios, measured against B(p,q,r)
itself. This comparison does not need the upper bound by the common gcd.
-/

namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y k C : ℕ}

def RatioLoss (p q r k x y z C : ℕ) : Prop :=
  C * (amount k p r * amount x y z) * pairs p q r <
    amount p q r * (pairs k p r * pairs x y z)

/-- Exact comparison retaining the factor a(k r) / a(y). -/
theorem sharpen (hp : 0<p) (hq : 0<q) (hr : 0<r) (hk : 0<k)
    (hw : Window p q r k x y z) (hv : mult 2 (p*q*r)=2) :
    a (k*r) * (amount k p r * amount x y z) * pairs p q r <
      2 * a k * a y * amount p q r * (pairs k p r * pairs x y z) := by
  have hx := hw.hx
  have hy := hw.hy
  have hz := hw.hz
  have h₀ := Nat.mul_le_mul (Nat.mul_le_mul (increasing.monotone hw.xy)
    (increasing.monotone hw.xz)) (increasing.monotone hw.yz)
  have h₁ := Nat.mul_le_mul (increasing.monotone hw.ux) (increasing.monotone hw.uz)
  have h₂ := increasing hw.limit
  rw [mult_eq 2, hv] at h₂
  have h₃ := Nat.mul_lt_mul_of_lt_of_le h₂ h₁ (Nat.mul_pos (pos _ (Nat.mul_pos hk hp))
    (pos _ hq))
  have hf := Nat.mul_lt_mul_of_pos_left h₃
    (Nat.mul_pos (Nat.mul_pos (pos _ (Nat.mul_pos hk hr))
      (Nat.mul_pos (pos _ (Nat.mul_pos (Nat.mul_pos hk hp) hr)) (singles_pos hk hp hr)))
      (Nat.mul_pos (pos _ (by omega : 0<y)) (pairs_pos hp hq hr)))
  unfold amount singles pairs at *
  calc
    _ = a (k*r)*(a (k*p*r)*(a k*a p*a r))*(a y*(a (p*q)*a (p*r)*a (q*r)))*
        (a (x*y*z)*(a x*a z)) := by ring
    _ < a (k*r)*(a (k*p*r)*(a k*a p*a r))*(a y*(a (p*q)*a (p*r)*a (q*r)))*
        (2*a (p*q*r)*(a (k*p)*a q)) := hf
    _ = 2*a k*a y*(a (p*q*r)*(a p*a q*a r))*(a (k*p)*a (k*r)*a (p*r))*
        (a (k*p*r)*a (p*q)*a (q*r)) := by ring
    _ ≤ 2*a k*a y*(a (p*q*r)*(a p*a q*a r))*(a (k*p)*a (k*r)*a (p*r))*
        (a (x*y)*a (x*z)*a (y*z)) := Nat.mul_le_mul_left _ h₀
    _ = _ := by ring

theorem sharpen_row (hp : 0<p) (hq : 0<q) (hr : 0<r) (hk : 0<k)
    (hw : Window p q r k x y z) (hv : mult 2 (p*q*r)=2)
    (hl : ¬ RatioLoss p q r k x y z C) :
    a (k*r)< 2 * a k * C * a y := by
  unfold RatioLoss at hl
  have h := sharpen hp hq hr hk hw hv
  rw [mul_assoc (2*a k*a y), mul_assoc (a (k*r))] at h
  apply Nat.lt_of_mul_lt_mul_right (a := ((amount k p r*amount x y z)*pairs p q r))
  exact (h.trans_le (Nat.mul_le_mul_left _ (le_of_not_gt hl))).trans_eq (by ring)

end A211384Jump17
#print axioms A211384Jump17.sharpen
#print axioms A211384Jump17.sharpen_row
