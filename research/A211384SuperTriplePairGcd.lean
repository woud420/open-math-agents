import A211384SuperTriplePairUniform

/-!
# The exact change in the gcd of two quotients
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace PairWindow

def common (p q d : ℕ) := (Q p d).gcd (Q q d)
def top (p q d : ℕ) := (Q p (q*d)).gcd (Q q (p*d))

theorem gcd_identity (p q d : ℕ) :
    a (p*q*d)*a d*common p q d = top p q d*(a (p*d)*a (q*d)) := by
  have h₁ : Q p (q*d)*a (q*d) = a (p*q*d) := by rw [mul_Q,mul_assoc]
  have h₂ : Q q (p*d)*a (p*d) = a (p*q*d) := by rw [mul_Q,←mul_assoc,mul_comm p]
  have h₃ : common p q d*a d = (a (q*d)).gcd (a (p*d)) := by
    rw [common,←Nat.gcd_mul_right,mul_Q,mul_Q,Nat.gcd_comm]
  have h₄ : top p q d*(a (p*d)*a (q*d)) =
      (a (p*q*d)*a (p*d)).gcd (a (p*q*d)*a (q*d)) := by
    rw [top,←Nat.gcd_mul_right,←mul_assoc,←mul_assoc,h₂,mul_right_comm (Q p (q*d)),h₁]
  rw [h₄,Nat.gcd_mul_left,Nat.gcd_comm (a (p*d)),←h₃];ring

theorem smaller (hp : 0<p) (_hq : 0<q) (hd : 0<d) (hv : Q 2 (p*q*d)=2)
    (ht : top p q d ≤ C*common p q d) :
    a (2*(p*q*d))*a d ≤ 2*C*(a (p*d)*a (q*d)) := by
  have hu := apos (Nat.mul_pos hp hd)
  rw [←mul_Q] at hu
  have hg : 0 < common p q d := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mul_pos_right hu)
  apply Nat.le_of_mul_le_mul_right _ hg
  rw [←mul_Q 2,hv]
  calc
    _ = 2*(a (p*q*d)*a d*common p q d) := by ring
    _ = 2*(top p q d*(a (p*d)*a (q*d))) := by rw [gcd_identity p q d]
    _ ≤ 2*(C*common p q d*(a (p*d)*a (q*d))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht)
    _ = _ := by ring

theorem arbitrary_base (hb : 0<B) (C : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ p d, Nat.Prime p → 1<d → Q 2 (p*q*d)=2 →
      ¬Failure (2*(p*q*d)) B → C*common p q d < top p q d := by
  filter_upwards [large_middle hb (2*C),eventually_gt_atTop 0] with q h hq p d hp hd hv he
  exact lt_of_not_ge fun ht => he (h p d hp hd (smaller hp.pos hq (by omega) hv ht))

end PairWindow

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.PairWindow.gcd_identity
#print axioms SuperGrowth.Triple.PairWindow.arbitrary_base
