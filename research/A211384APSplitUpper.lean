import A211384APMany

/-!
# Bounding the two character errors by the larger coefficient sum
-/
noncomputable section
namespace A211384AP
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000

variable {A z k n p q N D i : ℕ} {C : Twist} {P M U V : Rows}

private theorem between_signs {a b u v x d : ℝ} (hx : |x|≤1)
    (h₁ : a + u ≤ b + v) (h₂ : a + v ≤ b + u + d) :
    a - b + u*x - v*x ≤ d*((1-x)/2) := by
  obtain ⟨h₃,h₄⟩ := abs_le.mp hx
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0≤1+x by linarith),
    mul_le_mul_of_nonneg_right h₂ (show 0≤1-x by linarith)]

theorem Cert.splitPoint (hc : Cert C p q N D P M U V) (hχ : ∀ j, |C.value j|≤1)
    (hp : 0<p) (hq : 0<q) (hN : 0<N) (hi : 0 < i) :
    (dots (z/i) P:ℝ)*Λ i - (dots (z/i) M:ℝ)*Λ i +
      (terms C.part (z/i) U:ℝ)*C.value i*Λ i -
      (terms C.part (z/i) V:ℝ)*C.value i*Λ i ≤
    D*(if i ∈ Ioc (z/p) (z/q) then (1-C.value i)/2 * Λ i else 0) +
      (coeff P + max (coeff U) (coeff V) : ℕ) * (if i≤z/N then Λ i else 0) := by
  have h (j : ℕ) (hj : 0<j) : i≤z/j ↔ j≤z/i := by
    rw [Nat.le_div_iff_mul_le hj,Nat.le_div_iff_mul_le hi,mul_comm]
  have he : i ∈ Ioc (z/p) (z/q) ↔ q≤z/i ∧ z/i<p := by
    rw [mem_Ioc,←not_le,h p hp,h q hq];omega
  rw [←sub_mul,←add_mul,←sub_mul]
  simp only [he,h N hN]
  have hl := vonMangoldt_nonneg (n:=i)
  by_cases h₀ : z/i < N
  · obtain ⟨h₁,h₂⟩ := hc _ h₀
    have h₃ : (dots (z/i) P:ℝ) + terms C.part (z/i) U ≤
        dots (z/i) M + (terms C.part (z/i) V:ℝ) := by exact_mod_cast h₁
    have h₄ : (dots (z/i) P:ℝ) + terms C.part (z/i) V ≤
        dots (z/i) M + (terms C.part (z/i) U:ℝ) +
          (↑(if q ≤ z/i ∧ z/i < p then D else 0:ℕ):ℝ) := by exact_mod_cast h₂
    have h₅ := mul_le_mul_of_nonneg_right (between_signs (hχ i) h₃ h₄) hl
    rw [if_neg (not_le.mpr h₀),mul_zero,add_zero]
    refine h₅.trans_eq ?_
    split <;> simp [mul_assoc]
  rw [if_pos (le_of_not_gt h₀)]
  have h₁ : 0 ≤ (D:ℝ)*(if q ≤ z/i ∧ z/i < p then (1-C.value i)/2 * Λ i else 0) := by
    have ha := sub_nonneg.mpr (abs_le.mp (hχ i)).2
    split <;> positivity
  apply le_add_of_nonneg_of_le h₁
  apply mul_le_mul_of_nonneg_right _ hl
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr (dots_le (z/i) P)
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr (C.terms_bound (z/i) U)
  have h₄ := Nat.cast_le (α:=ℝ) |>.mpr (C.terms_bound (z/i) V)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (hχ i)
  have hu : (coeff U:ℝ) ≤ ((max (coeff U) (coeff V):ℕ):ℝ) := by exact_mod_cast le_max_left _ _
  have hv : (coeff V:ℝ) ≤ ((max (coeff U) (coeff V):ℕ):ℝ) := by exact_mod_cast le_max_right _ _
  rw [Nat.cast_add]
  rcases le_total (C.value i) 0 with h|h
  · linarith only [h₂,h₄,hv,Nat.cast_nonneg (α:=ℝ) (dots (z/i) M),
      mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (α:=ℝ) (terms C.part (z/i) V)),
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (terms C.part (z/i) U))]
  linarith only [h₂,h₃,hu,Nat.cast_nonneg (α:=ℝ) (dots (z/i) M),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (terms C.part (z/i) V)),
    mul_le_mul_of_nonneg_left h₆ (Nat.cast_nonneg (α:=ℝ) (terms C.part (z/i) U))]

theorem splitUpper (hc : Cert C p q N D P M U V) (hχ : ∀ i, |C.value i|≤1)
    (hp : 0<p) (hq : 0<q) (hN : 0<N) (hz : z=30*A*k)
    (hP : divides A P) (hM : divides A M) :
    bill A k P - bill A k M + C.weights z U - C.weights z V ≤
      D * C.target (z/p) (z/q) + (coeff P + max (coeff U) (coeff V) : ℕ) * ψ (z/N:ℕ) := by
  have h₁ : ψ (z/N:ℕ) = ∑ i ∈ Ioc 0 z, if i≤z/N then Λ i else 0 := by
    rw [psi,Nat.floor_natCast,←sum_filter]
    congr 1
    ext i
    simp only [mem_Ioc,mem_filter]
    have := Nat.div_le_self z N
    omega
  have h₂ : C.target (z/p) (z/q) =
      ∑ i ∈ Ioc 0 z, if i ∈ Ioc (z/p) (z/q) then (1-C.value i)/2 * Λ i else 0 := by
    rw [Twist.target,←sum_filter]
    congr 1
    ext i
    simp only [mem_Ioc,mem_filter]
    have := Nat.div_le_self z q
    have := Nat.zero_le (z/p)
    omega
  rw [plain_formula hz hP,plain_formula hz hM,C.weights_formula,C.weights_formula,h₁,h₂,
    ←sum_sub_distrib,←sum_add_distrib,←sum_sub_distrib,mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun i hi => hc.splitPoint hχ hp hq hN (mem_Ioc.mp hi).1

end A211384AP
#print axioms A211384AP.Cert.splitPoint
#print axioms A211384AP.splitUpper
