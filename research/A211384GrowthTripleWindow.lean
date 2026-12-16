import A211384TripleRatio

/-!
# Charging a stretched pair of factors to a shifted triple
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}
open A211384Short.Triple
variable {k D H t : ℕ}


/-- A lower bound of 1 on a(xyz) a(x) a(y) a(z) divided by the three pair terms. -/
def Balanced (x y z : ℕ) : Prop :=
  pairs x y z ≤ a (x*y*z)*singles x y z

/-- The strengthened lower bound of gcd(a p,a r)/D at the pair p,r. -/
def Strong (k p r D : ℕ) : Prop :=
  (a p).gcd (a r)*pairs k p r ≤ D*a (k*p*r)*singles k p r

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

theorem Window.target (hw : Window p q r k x y z) (hb : Balanced x y z) :
    a (k*p*r)*a (p*q)*a (q*r) ≤ a (2*(p*q*r))*singles x y z := by
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul (increasing.monotone hw.xy)
    (increasing.monotone hw.xz)) (increasing.monotone hw.yz)
  exact (h₁.trans hb).trans (Nat.mul_le_mul_right _ (increasing.monotone hw.limit.le))

theorem Window.charge (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (hw : Window p q r k x y z) (hb : Balanced x y z) (hs : Strong k p r D)
    (ht : a (2*(p*q*r))*singles p q r ≤ H*A211384Short.Triple.overlap p q r*pairs p q r) :
    a (k*p)*a (k*r)*a q ≤ D*H*a k*singles x y z := by
  have h₀ := hw.target hb
  let g := (a p).gcd (a r)
  have h₁ : A211384Short.Triple.overlap p q r ≤ g := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pos _ hp))
    (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left ..)) (Nat.gcd_dvd_right ..))
  have h₂ := ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left H h₁))
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (pos _ hp)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hg
    (Nat.mul_pos (pairs_pos hp hq hr) (Nat.mul_pos (pos _ hp) (pos _ hr))))
  unfold Strong pairs singles at *
  calc
    _ = ((a p).gcd (a r)*(a (k*p)*a (k*r)*a (p*r)))*
      (a (p*q)*a (q*r)*(a p*a q*a r)) := by unfold g;ring
    _ ≤ D*a (k*p*r)*(a k*a p*a r)*(a (p*q)*a (q*r)*(a p*a q*a r)) :=
      Nat.mul_le_mul_right _ hs
    _ = (a (k*p*r)*a (p*q)*a (q*r))*(D*(a k*a p*a r)*(a p*a q*a r)) := by ring
    _ ≤ a (2*(p*q*r))*(a x*a y*a z)*(D*(a k*a p*a r)*(a p*a q*a r)) :=
      Nat.mul_le_mul_right _ h₀
    _ = a (2*(p*q*r))*(a p*a q*a r)*((a x*a y*a z)*(D*(a k*a p*a r))) := by ring
    _ ≤ H*g*(a (p*q)*a (p*r)*a (q*r))*((a x*a y*a z)*(D*(a k*a p*a r))) :=
      Nat.mul_le_mul_right _ h₂
    _ = _ := by ring

theorem Window.limit_row (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (hw : Window p q r k x y z) (hb : Balanced x y z) (hs : Strong k p r D)
    (ht : a (2*(p*q*r))*singles p q r ≤ H*A211384Short.Triple.overlap p q r*pairs p q r) :
    a (k*r) ≤ D*H*a k*a y := by
  have h₀ := hw.charge hp hq hr hb hs ht
  have h₁ := Nat.mul_le_mul_left (a (k*r)) (Nat.mul_le_mul
    (increasing.monotone hw.ux) (increasing.monotone hw.uz))
  apply Nat.le_of_mul_le_mul_right _
    (Nat.mul_pos (pos _ (by have := hw.hx;omega : 0<x)) (pos _ (by have := hw.hz;omega : 0<z)))
  unfold singles at h₀
  exact h₁.trans ((show a (k*r)*(a (k*p)*a q)=a (k*p)*a (k*r)*a q by ring).trans_le
    (h₀.trans_eq (by ring)))

end A211384GrowthTriple
#print axioms A211384GrowthTriple.Window.target
#print axioms A211384GrowthTriple.Window.charge
#print axioms A211384GrowthTriple.Window.limit_row
