import A211384SixthProduct
import A211384SixthAvoid

/-!
# The matrix of the eight homogeneous forms

The eight forms have algebraic coefficients and determinant four.
Their product equals the expression bounded in SixthProduct.
-/

namespace A211384Sixth
open Finset Matrix
set_option maxHeartbeats 3000000

private def coefficient : Fin 8 → ℤ :=
  ![521,-3240,8343,-11248,8343,-3240,521,0]

def forms (A : ℕ) (α : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    if i.val = 7 then
      if j.val = 7 then 4 else -(A:ℝ)*coefficient j*α^(6-j.val)
    else
      (i.val.choose j.val : ℝ)*(-α)^(i.val-j.val)

def coordinates (c f L : ℕ) (j : Fin 8) : ℤ :=
  if j.val=7 then (L:ℤ) else (c:ℤ)^j.val*(f:ℤ)^(6-j.val)

def formProduct (M : Matrix (Fin 8) (Fin 8) ℝ) (v : Fin 8 → ℤ) :=
  ∏ i : Fin 8, |∑ j : Fin 8, M i j*(v j:ℝ)|

theorem forms_det (A : ℕ) (α : ℝ) : (forms A α).det=4 := by
  have ht : (forms A α).IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    have hi : i.val ≠ 7 := by omega
    simp [forms,hi,Nat.choose_eq_zero_of_lt hij]
  rw [Matrix.det_of_isLowerTriangular _ ht,Fin.prod_univ_eight]
  norm_num [forms]

theorem forms_algebraic {A B : ℕ} {α : ℝ} (h : α^6=(B:ℝ)/A) :
    ∀ i j, IsAlgebraic ℚ (forms A α i j) := by
  have h₀ : IsAlgebraic ℚ α := by
    exact ⟨Polynomial.X^6-Polynomial.C ((B:ℚ)/A),
      Polynomial.X_pow_sub_C_ne_zero (by decide : 0<6) _,by simp [h]⟩
  intro i j
  simp only [forms,of_apply]
  split
  · split
    · exact_mod_cast (isAlgebraic_natCast (R:=ℚ) (A:=ℝ) 4)
    exact (((isAlgebraic_natCast A).neg.mul (isAlgebraic_intCast _)).mul (h₀.pow _))
  exact (isAlgebraic_natCast _).mul (h₀.neg.pow _)

private theorem first_seven (A c f L : ℕ) (α : ℝ) (i : Fin 7) :
    (∑ j : Fin 8, forms A α i.castSucc j * (coordinates c f L j : ℝ)) =
     ((c:ℝ)-α*f)^i.val*f^(6-i.val) := by
  fin_cases i <;> norm_num [Fin.sum_univ_eight,forms,coordinates,Nat.choose] <;> ring

private theorem last_form (A c f L : ℕ) (α : ℝ) :
    (∑ j : Fin 8, forms A α (Fin.last 7) j * (coordinates c f L j : ℝ)) =
    4*(L:ℝ)-A*poly ((c:ℝ)-α*f) (α*f) := by
  norm_num [Fin.sum_univ_eight,forms,coordinates,poly,
    show coefficient 0 = 521 by rfl,show coefficient 1 = -3240 by rfl,
    show coefficient 2 = 8343 by rfl,show coefficient 3 = -11248 by rfl,
    show coefficient 4 = 8343 by rfl,show coefficient 5 = -3240 by rfl,
    show coefficient 6 = 521 by rfl]
  ring

theorem forms_value (A c f L : ℕ) (α : ℝ) :
    formProduct (forms A α) (coordinates c f L)=product A α c f L := by
  unfold formProduct product
  rw [Fin.prod_univ_castSucc,last_form]
  simp_rw [first_seven]
  rw [←Fin.prod_univ_eq_prod_range]

end A211384Sixth
