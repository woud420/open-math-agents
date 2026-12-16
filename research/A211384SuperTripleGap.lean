import A211384SuperTripleLink

/-!
# A bounded ratio across 2r and 9r/2 from three pair comparisons

Use three instances of the link between a fifth quotient and a
doubling quotient. The two short rows near 2r/3 supply the gap.
All the input points can vary independently in fixed intervals.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

private theorem combine_three {A R E F H I J U V L D K : ℕ}
    (h₁ : E*H*R^2 ≤ C*A^2*R*R) (h₂ : E*I*R^2 ≤ C*A^2*R*U)
    (h₃ : F*J*R^2 ≤ C*A^2*V*L)
    (h₄ : A*A ≤ B*D*R) (h₅ : V*A ≤ B*K*R)
    (hu : U ≤ H) (hl : L ≤ I) (hk : K ≤ E) (hd : D ≤ F) (hd' : D ≤ J)
    (hr : 0<R) (ha : 0<A) (hh : 0<H) (hi : 0<I) (hv : 0<V) :
    E ≤ B^3*C^3*A := by
  apply Nat.le_of_mul_le_mul_right _
    (by positivity : 0<A^5*V*H*I*R^6)
  calc
    _ = E*((A*A)^2*(V*A))*H*I*R^6 := by ring
    _ ≤ E*((B*D*R)^2*(B*K*R))*H*I*R^6 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left h₄ 2) h₅))))
    _ = B^3*E*H*I*R^3*(K*(D*D))*R^6 := by ring
    _ ≤ B^3*E*H*I*R^3*(E*(F*J))*R^6 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul hk (Nat.mul_le_mul hd hd')))
    _ = B^3*R^3*((E*H*R^2)*(E*I*R^2)*(F*J*R^2)) := by ring
    _ ≤ B^3*R^3*((C*A^2*R*R)*(C*A^2*R*U)*(C*A^2*V*L)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃)
    _ ≤ B^3*R^3*((C*A^2*R*R)*(C*A^2*R*H)*(C*A^2*V*I)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu))
        (Nat.mul_le_mul_left _ hl))
    _ = _ := by ring

/-- The larger scales are unrestricted as long as the comparisons
give the three product bounds. -/
theorem pair_gap {s u v w m n : ℕ}
    (hr : 0<r)
    (hs : 90*r ≤ 100*s ∧ 100*s ≤ 91*r)
    (ht : 90*r ≤ 100*t ∧ 100*t ≤ 91*r)
    (hu : 170*r ≤ 100*u ∧ 100*u ≤ 171*r)
    (hv : 130*r ≤ 100*v ∧ 100*v ≤ 131*r)
    (hw : 320*r ≤ 100*w ∧ 100*w ≤ 321*r)
    (hm : 67*r ≤ 100*m ∧ 100*m ≤ 68*r)
    (hn : 67*r ≤ 100*n ∧ 100*n ≤ 68*r)
    (h₁ : a (5*s)*a (2*t)*a r^2 ≤ C*a (2*r)^2*a s*a t)
    (h₂ : a (5*s)*a (2*u)*a r^2 ≤ C*a (2*r)^2*a s*a u)
    (h₃ : a (5*v)*a (2*w)*a r^2 ≤ C*a (2*r)^2*a v*a w)
    (h₄ : Q 3 m ≤ B*Q 3 (3*m)) (h₅ : Q 2 n ≤ B*Q 2 (3*n)) :
    a (5*s) ≤ B^3*C^3*a (2*r) := by
  have hh := row_comparison (x:=3) (y:=3) (d:=m) h₄
  have hi := row_comparison (x:=2) (y:=3) (d:=n) h₅
  have hj := increasing.monotone (by omega : 2*r≤3*m)
  apply combine_three (U:=a u) (H:=a (2*t)) (I:=a (2*u)) (D:=a (3*3*m)) (K:=a (2*3*n))
    _ _ h₃ _ _ _ _ _ _ _ (apos hr) (apos (by omega)) (apos (by omega)) (apos (by omega))
      (apos (by omega))
  · exact h₁.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (increasing.monotone (by omega))) (increasing.monotone (by omega)))
  · exact h₂.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (increasing.monotone (by omega))))
  · exact (Nat.mul_le_mul hj hj).trans (hh.trans (Nat.mul_le_mul_left _
      (increasing.monotone (by omega))))
  · exact (Nat.mul_le_mul (increasing.monotone (by omega : v≤2*n))
      (increasing.monotone (by omega : 2*r≤3*n))).trans
        (hi.trans (Nat.mul_le_mul_left _ (increasing.monotone (by omega))))
  all_goals exact increasing.monotone (by omega)

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.pair_gap
