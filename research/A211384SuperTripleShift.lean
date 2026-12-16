import A211384SuperTripleTotal

/-!
# Two multiplicative errors in a shifted comparison
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Uniform
variable {k D H : ℕ}

/-- A lower bound of 1/B on a(xyz) a(x) a(y) a(z) divided by the three pair terms. -/
def Balanced (x y z B : ℕ) : Prop :=
  pairs x y z ≤ B*(a (x*y*z)*singles x y z)

/-- The strengthened lower bound of cost(p,q,r)/D at the pair p,r. -/
def Strong (k p q r D : ℕ) : Prop :=
  cost p q r*pairs k p r ≤ D*a (k*p*r)*singles k p r

/-- The numerical constraints of the three target intervals. -/
structure Window (p q r k x y z : ℕ) : Prop where
  hx : 1<x
  hy : 1<y
  hz : 1<z
  ox : ¬2∣x
  oy : ¬2∣y
  ux : x≤k*p
  uz : z≤q
  xy : k*p*r≤x*y
  xz : p*q≤x*z
  yz : q*r≤y*z
  limit : x*y*z<2*(p*q*r)

theorem Window.target (hw : Window p q r k x y z) (hb : Balanced x y z B) :
    a (k*p*r)*a (p*q)*a (q*r) ≤ B*(a (2*(p*q*r))*singles x y z) := by
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul (increasing.monotone hw.xy)
    (increasing.monotone hw.xz)) (increasing.monotone hw.yz)
  exact (h₁.trans hb).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (increasing.monotone hw.limit.le)))

theorem Window.charge (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (hw : Window p q r k x y z) (hb : Balanced x y z B) (hs : Strong k p q r D)
    (ht : a (2*(p*q*r))*singles p q r ≤ H*cost p q r*pairs p q r) :
    a (k*p)*a (k*r)*a q ≤ B*D*H*a k*singles x y z := by
  have h₀ := hw.target hb
  have hg := cost_pos p q r
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hg
    (Nat.mul_pos (pairs_pos hp hq hr) (Nat.mul_pos (apos hp) (apos hr))))
  unfold Strong pairs singles at *
  calc
    _ = (cost p q r*(a (k*p)*a (k*r)*a (p*r)))*
      (a (p*q)*a (q*r)*(a p*a q*a r)) := by ring
    _ ≤ D*a (k*p*r)*(a k*a p*a r)*(a (p*q)*a (q*r)*(a p*a q*a r)) :=
      Nat.mul_le_mul_right _ hs
    _ = (a (k*p*r)*a (p*q)*a (q*r))*(D*(a k*a p*a r)*(a p*a q*a r)) := by ring
    _ ≤ B*(a (2*(p*q*r))*(a x*a y*a z))*(D*(a k*a p*a r)*(a p*a q*a r)) :=
      Nat.mul_le_mul_right _ h₀
    _ = a (2*(p*q*r))*(a p*a q*a r)*(B*(a x*a y*a z)*(D*(a k*a p*a r))) := by ring
    _ ≤ H*cost p q r*(a (p*q)*a (p*r)*a (q*r))*(B*(a x*a y*a z)*(D*(a k*a p*a r))) :=
      Nat.mul_le_mul_right _ ht
    _ = _ := by ring

theorem Window.limit_row (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (hw : Window p q r k x y z) (hb : Balanced x y z B) (hs : Strong k p q r D)
    (ht : a (2*(p*q*r))*singles p q r ≤ H*cost p q r*pairs p q r) :
    a (k*r) ≤ B*D*H*a k*a y := by
  have h₀ := hw.charge hp hq hr hb hs ht
  have h₁ := Nat.mul_le_mul_left (a (k*r)) (Nat.mul_le_mul
    (increasing.monotone hw.ux) (increasing.monotone hw.uz))
  apply Nat.le_of_mul_le_mul_right _
    (Nat.mul_pos (apos (by have := hw.hx;omega : 0<x)) (apos (by have := hw.hz;omega : 0<z)))
  unfold singles at h₀
  exact h₁.trans ((show a (k*r)*(a (k*p)*a q)=a (k*p)*a (k*r)*a q by ring).trans_le
    (h₀.trans_eq (by ring)))


end Uniform

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Window.limit_row
