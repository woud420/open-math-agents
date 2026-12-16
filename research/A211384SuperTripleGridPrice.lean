import A211384SuperTripleShift

/-!
# An explicit contribution to the triple cost from two smooth comparisons
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Seven
variable {u v m n k : ℕ}


def Far (p m : ℕ) := 29*p ≤ 50*m ∧ 5*m ≤ 3*p

theorem Far.pair {p m q n : ℕ} (hp : Far p m) (hq : Far q n) :
    p*q ≤ 3*m*n := by
  nlinarith only [Nat.mul_le_mul hp.1 hq.1,Nat.zero_le (p*q)]

theorem Far.top (hu : Far p m) (hv : Far r n) (hw : Far q z)
    (hp : 0<p) (hq : 0<q) (hr : 0<r) :
    3*m*(3*n)*z < 2*(p*q*r) := by
  nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul hu.2 hv.2) hw.2,
    Nat.mul_pos (Nat.mul_pos hp hq) hr]

/-- Isolate the contribution of the two smooth triples to the cost. -/
theorem charge (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ha : a (2*(p*q*r)) ≤ G*M (p*q*r)) (hu : Far p m) (hv : Far r n) (hw : Far q z)
    (h₁ : Balanced (3*m) (3*n) z B) (h₂ : Balanced 3 (3*m) n B) :
    a (3*(3*m))*a p ≤ 4*B^2*G*cost p q r*(a (3*m)*a (3*m)) := by
  have hm : 0<m := by have := hp.pos;have := hu.1;omega
  have hn : 0<n := by have := hr.pos;have := hv.1;omega
  have hz : 0<z := by have := hq.pos;have := hw.1;omega
  have h₀ := paid hp hq hr ha
  have h₃ := increasing.monotone (hu.pair hv)
  have h₄ := increasing.monotone (hu.pair hw)
  have h₅ := increasing.monotone (hw.pair hv)
  have h₆ := increasing.monotone (hu.top hv hw hp.pos hq.pos hr.pos).le
  have h₇ := increasing.monotone (show z≤q by have := hw.2;omega)
  have h₈ := increasing.monotone (show n≤r by have := hv.2;omega)
  rw [mul_assoc 3 z n,mul_comm z n,←mul_assoc] at h₅
  have h₉ : a (3*(3*m))*a (3*n)*a (p*r) ≤
      B*(a (3*m*(3*n))*(4*a (3*m)*a n)) := by
    unfold Balanced pairs singles at h₂
    rw [show a 3 = 4 by decide,show 3*(3*m)*n=3*m*(3*n) by ring] at h₂
    exact (Nat.mul_le_mul_left _ h₃).trans h₂
  have h₁₀ : a (3*m*(3*n))*a (p*q)*a (q*r) ≤
      B*(a (2*(p*q*r))*(a (3*m)*a (3*n)*a z)) := by
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₄) h₅).trans
      (h₁.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₆)))
  have h₁₁ := Nat.mul_pos (pairs_pos hp.pos hq.pos hr.pos)
    (Nat.mul_pos (apos (show 0<3*n by omega)) (Nat.mul_pos (apos hq.pos) (apos hr.pos)))
  apply Nat.le_of_mul_le_mul_right _ h₁₁
  unfold pairs singles at *
  calc
    _ = (a (3*(3*m))*a (3*n)*a (p*r)) * (a (p*q)*a (q*r)*(a p*a q*a r)) := by ring
    _ ≤ B*(a (3*m*(3*n))*(4*a (3*m)*a n)) * (a (p*q)*a (q*r)*(a p*a q*a r)) :=
      Nat.mul_le_mul_right _ h₉
    _ = (a (3*m*(3*n))*a (p*q)*a (q*r)) * (B*4*a (3*m)*a n*(a p*a q*a r)) := by ring
    _ ≤ B*(a (2*(p*q*r))*(a (3*m)*a (3*n)*a z)) *
        (B*4*a (3*m)*a n*(a p*a q*a r)) := Nat.mul_le_mul_right _ h₁₀
    _ = (a (2*(p*q*r))*(a p*a q*a r)) *
        (4*B^2*(a (3*m)*a (3*m))*a (3*n)*(a z*a n)) := by ring
    _ ≤ (G*cost p q r*(a (p*q)*a (p*r)*a (q*r))) *
        (4*B^2*(a (3*m)*a (3*m))*a (3*n)*(a q*a r)) :=
      Nat.mul_le_mul h₀ (Nat.mul_le_mul_left _ (Nat.mul_le_mul h₇ h₈))
    _ = _ := by ring

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.charge
