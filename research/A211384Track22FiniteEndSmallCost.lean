import A211384Track22FiniteEndThirdDifference
import A211384Track22InterpExtraInherit
import A211384Track22SevenSmall

/-!
# Local obstructions at the two smallest triples
-/
namespace A211384Rounding

variable {x n : Nat}

theorem small_thirty_cost (hx : 0<x) (hc : ThreePrimesOnly 2 3 5 x)
    (hm : a (2*(30*x))=modulus (2*(30*x))) :
    Q 2 (30*x)*a (6*x)*a (10*x) ≤ a (12*x)*a (20*x) := by
  rw [show 30=2*(3*5) by decide,Nat.mul_assoc 2 (3*5),Nat.mul_assoc 3 5] at hm
  have ht := fo_two_upper twoPrime threePrime fivePrime (by omega : 0<2*x)
    (by
      intro d hd he
      apply hc _ hd
      apply Nat.dvd_trans he
      exact ⟨3*5,by ac_rfl⟩)
    (show a (2*(3*(5*(2*x))))≤1*modulus (2*(3*(5*(2*x)))) by
      rw [show 2*(3*(5*(2*x)))=2*(2*(3*(5*x))) by ac_rfl,hm,Nat.one_mul])
  rw [Nat.one_mul,show 3*(5*(2*x))=30*x by omega,show 5*(2*x)=10*x by omega,
    show 3*(2*x)=6*x by omega,Nat.mul_comm (Q 2 (10*x))] at ht
  have hd := Nat.mul_le_mul_right (a (6*x)*a (10*x)) ht
  rw [Nat.mul_mul_mul_comm (Q 2 (6*x)),quot,quot,show 2*(6*x)=12*x by omega,
    show 2*(10*x)=20*x by omega] at hd
  rwa [Nat.mul_assoc]

theorem small_105_cost (hx : 0<x) (hc : ThreePrimesOnly 3 5 7 x)
    (hz : a (105*x)=modulus (105*x)) (hm : a (2*(105*x))=modulus (2*(105*x))) :
    Q 2 (105*x)*a (105*x)*a (10*x)*a (14*x) ≤ a (30*x)*a (42*x)*a (70*x) := by
  rw [show 105*x=3*(5*(7*x)) by omega] at hz hm
  have hd := end_triple_inherit twoPrime threePrime fivePrime sevenPrime hx hc hz hm
  rw [Nat.mul_left_comm 2 7] at hd
  have hh := end_triple_cost (by decide : 1<3) (by decide : 1<5) (by decide : 1<7)
    (by omega : 0<2*x) hd
  have hg : G 3 5 (2*x)*a (2*x) ∣ a (3*(2*x)) := by
    rw [←quot 3 (2*x)]
    exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_left ..) _
  rw [show 3*(5*(7*(2*x)))=2*(105*x) by omega,←quot 2 (105*x),
    show 5*(2*x)=10*x by omega,show 7*(2*x)=14*x by omega,
    show 3*(10*x)=30*x by omega,show 3*(14*x)=42*x by omega,
    show 5*(14*x)=70*x by omega] at hh
  have ha : Q 2 (105*x)*a (105*x)*a (10*x)*a (14*x)∣a (30*x)*a (42*x)*a (70*x) := by
    apply Nat.dvd_of_mul_dvd_mul_right (positive (by omega : 0<3*(2*x)))
    rw [Nat.mul_right_comm _ (a (14*x)),Nat.mul_right_comm _ (a (10*x))]
    apply Nat.dvd_trans hh
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm _ (a (3*(2*x))),←Nat.mul_assoc (a (3*(2*x))),←Nat.mul_assoc (a (3*(2*x)))]
    exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right hg _) _) _
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (positive (by omega)) (positive (by omega)))
    (positive (by omega))) ha

end A211384Rounding
#print axioms A211384Rounding.small_thirty_cost
#print axioms A211384Rounding.small_105_cost
