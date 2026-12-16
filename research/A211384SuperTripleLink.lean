import A211384SuperTripleRows

/-!
# Comparing a fifth quotient and a doubling quotient at unrelated bases

At n = 2pr, suppose the square comparison at scale three holds
just above pr/3. For 5us ≤ vt below n, with us above the square
base, the pair of comparisons at (5,u,s) and (2,v,t) gives a
bound on the product of the fifth and doubling quotients.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
variable {s u v m : ℕ}

/-- Normalize the three row inequalities against the cost at 2pr. -/
private theorem normalize_pair {D R A L Z E F U V W : ℕ}
    (hd : 0<D) (hw : 0<W)
    (h : Z*R ≤ C*(A*D)) (h₁ : D*D ≤ B*Z*L)
    (h₂ : E*L ≤ B*W*U) (h₃ : F*W ≤ B*Z*V) :
    E*F*R^2 ≤ B^3*C^2*A^2*U*V := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pow_pos hd 2) hw)
  calc
    _ = E*F*(D*D)*R^2*W := by ring
    _ ≤ E*F*(B*Z*L)*R^2*W := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁))
    _ = B*Z*R^2*((E*L)*(F*W)) := by ring
    _ ≤ B*Z*R^2*((B*W*U)*(B*Z*V)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h₂ h₃)
    _ = B^3*(Z*R)^2*U*V*W := by ring
    _ ≤ B^3*(C*(A*D))^2*U*V*W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))))
    _ = _ := by ring

theorem pair_link (hp : 0<p) (hr : 0<r)
    (h : a (4*(p*r))*a r ≤ C*(a (2*r)*a (p*r)))
    (hm : p*r ≤ 3*m) (hm' : 9*m ≤ 4*(p*r))
    (hs : m ≤ u*s) (ht : 5*(u*s) ≤ v*t) (ht' : v*t ≤ 2*(p*r))
    (h₁ : Q 3 m ≤ B*Q 3 (3*m))
    (h₂ : Q 5 s ≤ B*Q 5 (u*s)) (h₃ : Q 2 t ≤ B*Q 2 (v*t)) :
    a (5*s)*a (2*t)*a r^2 ≤ B^3*C^2*a (2*r)^2*a s*a t := by
  have hd := Nat.mul_pos hp hr
  have h₀ := row_comparison (x:=3) (y:=3) (d:=m) h₁
  have h₄ := row_comparison (x:=5) (y:=u) (d:=s) h₂
  have h₅ := row_comparison (x:=2) (y:=v) (d:=t) h₃
  rw [mul_assoc 5 u s] at h₄
  rw [mul_assoc 2 v t] at h₅
  apply normalize_pair (apos hd) (apos (by omega : 0<5*(u*s))) h
  · have hh := increasing.monotone hm
    exact (Nat.mul_le_mul hh hh).trans (h₀.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (increasing.monotone (by omega)))))
  · exact (Nat.mul_le_mul_left _ (increasing.monotone hs)).trans h₄
  · exact (Nat.mul_le_mul_left _ (increasing.monotone ht)).trans
      (h₅.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (increasing.monotone (by omega)))))

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.pair_link
