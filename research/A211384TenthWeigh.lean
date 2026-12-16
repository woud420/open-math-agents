import A211384TenthTerms

/-!
# Exact kernel and main term estimates for lists of weights
-/
noncomputable section
namespace A211384Tenth
open A211384Short
open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

variable {A z k d : ℕ} {L : Rows}

theorem bill_formula (hz : z=30*A*k) (hl : valid A L) :
    bill A k L = ∑ i ∈ Ioc 0 z, (dots (z/i) L : ℝ)*Λ i := by
  induction L with
  | nil => simp [bill,dots]
  | cons x L ih =>
    obtain ⟨d,c⟩ := x
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hl
    have hh := denom hl.1.1 hz
    rw [bill,weight_dots _ z (hh.le.trans (Nat.div_le_self ..)),ih hl.2,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [hh,Nat.div_div_eq_div_mul,mul_comm d i,←Nat.div_div_eq_div_mul,dots]
    push_cast
    ring

theorem bill_control (ha : 0<A) (hk : 0<k) (hz : z=30*A*k) (hl : valid A L) :
    |bill A k L - rate*size A L*k| ≤ 3*coeff L*(log z+1) := by
  induction L with
  | nil => simp [bill,coeff,size]
  | cons x L ih =>
    obtain ⟨d,c⟩ := x
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hl
    have hh := denom hl.1.1 hz
    have h₀ := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd ha hl.1.1)
      (Nat.pos_of_dvd_of_pos hl.1.1 ha)) hk
    have h₁ := log_le_log (show 0 < 30*(((A/d)*k:ℕ):ℝ) by positivity)
      (show 30*(((A/d)*k:ℕ):ℝ) ≤ z by exact_mod_cast hh.le.trans (Nat.div_le_self ..))
    obtain ⟨h₂,h₃⟩ := weight_error h₀
    have h₄ : |weight (A/d*k)-rate*(((A/d)*k:ℕ):ℝ)| ≤ 3*(log z+1) := by
      apply abs_le.mpr
      have h₅ := log_natCast_nonneg z
      constructor <;> linarith
    have h₆ := mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℝ) c)
    rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) c),←abs_mul,abs_of_nonneg
      (Nat.cast_nonneg (α:=ℝ) c)] at h₆
    rw [bill,size,coeff]
    have h₇ := (abs_add_le _ _).trans (add_le_add h₆ (ih hl.2))
    push_cast at h₇ ⊢
    rw [show (c:ℝ)*weight (A/d*k)+bill A k L-rate*(c*↑(A/d)+(size A L:ℝ))*k =
      (c:ℝ)*(weight (A/d*k)-rate*((↑(A/d):ℝ)*k))+
      (bill A k L-rate*(size A L:ℝ)*k) by ring]
    exact h₇.trans (le_of_eq (by ring))

end A211384Tenth
#print axioms A211384Tenth.bill_formula
#print axioms A211384Tenth.bill_control
