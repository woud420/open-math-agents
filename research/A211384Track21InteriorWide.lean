import A211384Track21QuadWidth
import A211384Track20FirstOverlap

/-!
# One doubling quotient and four growth caps for an aligned interval

The doubling quotient at five million exceeds the ratios from
any width above 1,250,000 to a point chosen from a list of four.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}

open A211384GreedyTable.Fifth A211384Bit19
set_option exponentiation.threshold 3000
set_option maxHeartbeats 200000000

theorem five_anchor : 2^840< mult 2 5000000 := by
  let ds := [4933500,3289000,1973400,897000,759000,429000]
  have hb : 0<readTerm 5000000 ∧ 2^840*readTerm 5000000<jointRead ds := by
    unfold ds
    decide +kernel
  have hc : ∀ i ∈ ds, 0< i ∧ i≤5000000 ∧ i∣9867000 := by
    unfold ds
    decide
  apply Nat.lt_of_mul_lt_mul_right (a:=a 5000000)
  rw [←mult_eq,←readTerm_eq (by decide) (by decide) hb.1.ne']
  exact hb.2.trans_le ((Nat.le_of_dvd (pos _ (by decide : 0<9867000))
    (jointRead_dvd hc ((Nat.zero_le _).trans_lt hb.2))).trans
      (increasing.monotone (by decide)))

private theorem wide_cap (hx : 0< x ∧ x≤5000000) (hy : 0< y ∧ y≤5000000)
    (ht : x≤t)
    (hc : 0<readTerm x ∧ 0<readTerm y ∧ readTerm y≤2^840*readTerm x) :
    a y≤2^840*a t := by
  rw [readTerm_eq hx.1 hx.2 hc.1.ne',readTerm_eq hy.1 hy.2 hc.2.1.ne'] at hc
  exact hc.2.2.trans (Nat.mul_le_mul_left _ (increasing.monotone ht))

theorem five_choices (ht : 1250000≤t) :
    ∃ i : ℕ, 4000000≤ i ∧ i≤4*t ∧ i≤5000000 ∧
      (2*t+900000≤ i ∨ i=5000000) ∧ a i≤2^840*a t := by
  by_cases ha : t≤1490000
  · refine ⟨4000000,by decide,by omega,by decide,.inl (by omega),?_⟩
    exact wide_cap (by decide) (by decide) ht (by decide +kernel)
  by_cases hb : t≤1672500
  · refine ⟨4560000,by decide,by omega,by decide,.inl (by omega),?_⟩
    exact wide_cap (x:=1490000) (by decide) (by decide) (by omega) (by decide +kernel)
  by_cases hc : t≤1875500
  · refine ⟨4700000,by decide,by omega,by decide,.inl (by omega),?_⟩
    exact wide_cap (x:=1672500) (by decide) (by decide) (by omega) (by decide +kernel)
  refine ⟨5000000,by decide,by omega,by decide,.inr rfl,?_⟩
  exact wide_cap (x:=1875500) (by decide) (by decide) (by omega) (by decide +kernel)

end A211384Track20
#print axioms A211384Track20.five_anchor
#print axioms A211384Track20.five_choices
