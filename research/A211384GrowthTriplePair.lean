import A211384GrowthTripleDichotomy

/-!
# Coupled bounds on the two balance ratios at a drop
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}
open A211384Short.Triple
variable {k D H t : ℕ}


/-- Numerator of the balance ratio. The denominator is `pairs`. -/
def amount (x y z : ℕ) := a (x*y*z)*singles x y z

/-- A restriction on the product of two earlier balance ratios. -/
def PairBound (p q r k x y z H : ℕ) : Prop :=
  amount k p r * amount x y z <
    H*a k*A211384Short.Triple.overlap p q r * (pairs k p r*pairs x y z)

theorem Window.bound (hp : 0<p) (hq : 0<q) (hr : 0<r) (hk : 0<k)
    (hw : Window p q r k x y z) (hy : y≤k*r)
    (ht : a (2*(p*q*r))*singles p q r ≤ H*A211384Short.Triple.overlap p q r*pairs p q r) :
    PairBound p q r k x y z H := by
  have hx := hw.hx
  have hy₀ := hw.hy
  have hz := hw.hz
  have h₀ := Nat.mul_le_mul (Nat.mul_le_mul (increasing.monotone hw.xy)
    (increasing.monotone hw.xz)) (increasing.monotone hw.yz)
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul (increasing.monotone hw.ux)
    (increasing.monotone hy)) (increasing.monotone hw.uz)
  have h₂ := Nat.mul_lt_mul_of_pos_right (increasing hw.limit)
    (singles_pos (by omega : 0<x) (by omega : 0<y) (by omega : 0<z))
  have h₃ := Nat.mul_lt_mul_of_pos_left h₂
    (Nat.mul_pos (pos _ (Nat.mul_pos (Nat.mul_pos hk hp) hr)) (singles_pos hk hp hr))
  apply Nat.lt_of_mul_lt_mul_right (a:=a q)
  unfold amount singles pairs at *
  calc
    _ < a (k*p*r)*(a k*a p*a r)*(a (2*(p*q*r))*(a x*a y*a z))*a q :=
      Nat.mul_lt_mul_of_pos_right h₃ (pos _ hq)
    _ = a (2*(p*q*r))*(a p*a q*a r)*(a (k*p*r)*a k*(a x*a y*a z)) := by ring
    _ ≤ (H*A211384Short.Triple.overlap p q r*(a (p*q)*a (p*r)*a (q*r)))*
        (a (k*p*r)*a k*(a (k*p)*a (k*r)*a q)) :=
      Nat.mul_le_mul ht (Nat.mul_le_mul_left _ h₁)
    _ = (H*a k*A211384Short.Triple.overlap p q r*(a (k*p)*a (k*r)*a (p*r)))*
        (a (k*p*r)*a (p*q)*a (q*r))*a q := by ring
    _ ≤ (H*a k*A211384Short.Triple.overlap p q r*(a (k*p)*a (k*r)*a (p*r)))*
        (a (x*y)*a (x*z)*a (y*z))*a q :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₀)
    _ = _ := by ring

theorem two_bound (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 3≤p) (h : p<q) (h' : q<r) (hv : mult 2 (p*q*r)=2)
    (ha : a (p*q*r)≤H*M (p*q*r)) :
    ∃ x y z, Window p q r 2 x y z ∧ 2*y≤3*r ∧ PairBound p q r 2 x y z (2*H) := by
  obtain ⟨x,y,z,hw,hy⟩ := two_shift hp hq hp₀ h (large_r hp hq hr h h' hv)
  exact ⟨x,y,z,hw,hy,hw.bound hp.pos hq.pos hr.pos (by decide) (by omega)
    (pair_upper hp hq hr hv ha)⟩

theorem three_bound (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 3≤p) (h : p<q) (h' : q<r) (hv : mult 2 (p*q*r)=2)
    (ha : a (p*q*r)≤H*M (p*q*r)) (h₀ : p≠3 ∨ q≠7) :
    ∃ x y z, Window p q r 3 x y z ∧ y≤2*r ∧ PairBound p q r 3 x y z (2*H) := by
  obtain ⟨x,y,z,hw,hy⟩ := three_shift hp hq hp₀ h (large_r hp hq hr h h' hv) h₀
  exact ⟨x,y,z,hw,hy,hw.bound hp.pos hq.pos hr.pos (by decide) (by omega)
    (pair_upper hp hq hr hv ha)⟩

end A211384GrowthTriple
#print axioms A211384GrowthTriple.Window.bound
#print axioms A211384GrowthTriple.two_bound
#print axioms A211384GrowthTriple.three_bound
