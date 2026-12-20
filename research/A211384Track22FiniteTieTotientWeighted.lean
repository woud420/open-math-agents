import A211384Track22FiniteTieTotientDescent

/-!
# Logarithmic first moment of squarefree reciprocal weights
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open Finset

noncomputable def tieEuler (S : Finset ℕ) : ℝ := ∏ p∈S, (1+(p : ℝ)⁻¹)
def tieItem (D : Finset ℕ) := ∏ p∈D, p

theorem tie_euler_weight (S : Finset ℕ) :
    (∑ D∈S.powerset, (tieItem D : ℝ)⁻¹) = tieEuler S := by
  unfold tieEuler tieItem
  rw [Finset.prod_one_add]
  simp only [Nat.cast_prod, Finset.prod_inv_distrib]

theorem tie_item_pos {S D : Finset ℕ} (h : ∀ p∈S, Nat.Prime p) (hD : D∈S.powerset) :
    0<tieItem D :=
  Finset.prod_pos (fun p hp => (h p (Finset.mem_powerset.mp hD hp)).pos)

theorem tie_euler_average (S : Finset ℕ) (h : ∀ p∈S, Nat.Prime p) :
    (∑ D∈S.powerset, Real.log (tieItem D)*(tieItem D : ℝ)⁻¹) =
      tieEuler S * ∑ p∈S, Real.log p / (p+1 : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [tieItem]
  | @insert p S hp ih =>
    have h' : ∀ p∈S, Nat.Prime p := fun p hp => h p (mem_insert_of_mem hp)
    have hp' : (0:ℝ)<p := by exact_mod_cast (h _ (mem_insert_self ..)).pos
    have hD : ∀ D∈S.powerset,
        Real.log (tieItem (insert p D))*(tieItem (insert p D) : ℝ)⁻¹ =
          (Real.log p*(p : ℝ)⁻¹)*(tieItem D : ℝ)⁻¹ +
          (p : ℝ)⁻¹*(Real.log (tieItem D)*(tieItem D : ℝ)⁻¹) := by
      intro D hd
      have hn : p∉D := fun ht => hp (mem_powerset.mp hd ht)
      have hd' : (0:ℝ)<tieItem D := by exact_mod_cast tie_item_pos h' hd
      rw [show tieItem (insert p D) = p*tieItem D by exact prod_insert hn,
        Nat.cast_mul,Real.log_mul hp'.ne' hd'.ne',mul_inv_rev]
      ring
    rw [sum_powerset_insert hp, sum_congr rfl hD, sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, tie_euler_weight, ih h',
      sum_insert hp,show tieEuler (insert p S) = (1+(p:ℝ)⁻¹)*tieEuler S by unfold tieEuler; rw [prod_insert hp]]
    field_simp
    ring

end A211384Rounding
#print axioms A211384Rounding.tie_euler_weight
#print axioms A211384Rounding.tie_item_pos
#print axioms A211384Rounding.tie_euler_average
