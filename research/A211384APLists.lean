import A211384APCharacter

/-!
# Certified weighted sums for a character and the untwisted Chebyshev weight
-/
noncomputable section
namespace A211384AP
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000

variable {A z k : ℕ} {L : Rows}

def divides (A : ℕ) : Rows → Bool
  | [] => true
  | (d,_)::L => decide (d∣A) && divides A L

theorem plain_formula (hz : z=30*A*k) (hl : divides A L) :
    bill A k L = ∑ i ∈ Ioc 0 z, (dots (z/i) L : ℝ)*Λ i := by
  induction L with
  | nil => simp [bill,dots]
  | cons x L ih =>
    obtain ⟨d,c⟩ := x
    simp only [divides,Bool.and_eq_true,decide_eq_true_eq] at hl
    have hh := denom hl.1 hz
    rw [bill,weight_dots _ z (hh.le.trans (Nat.div_le_self ..)),ih hl.2,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [hh,Nat.div_div_eq_div_mul,mul_comm d i,←Nat.div_div_eq_div_mul,dots]
    push_cast
    ring

theorem plain_bound (ha : 0<A) (hk : 0<k) (hz : z=30*A*k) (hl : divides A L) :
    |bill A k L - rate*size A L*k| ≤ 3*coeff L*(log z+1) := by
  induction L with
  | nil => simp [bill,coeff,size]
  | cons x L ih =>
    obtain ⟨d,c⟩ := x
    simp only [divides,Bool.and_eq_true,decide_eq_true_eq] at hl
    have hh := denom hl.1 hz
    have h₀ := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd ha hl.1)
      (Nat.pos_of_dvd_of_pos hl.1 ha)) hk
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



def terms (f : ℕ → ℕ) (n : ℕ) : Rows → ℕ
  | [] => 0
  | (d,c)::L => c*f (n/d) + terms f n L

def Twist.weights (C : Twist) (z : ℕ) : Rows → ℝ
  | [] => 0
  | (d,c)::L => (c:ℝ)*C.total (z/d) + C.weights z L

variable (C : Twist)

theorem Twist.terms_bound (n : ℕ) (L : Rows) : terms C.part n L ≤ coeff L := by
  induction L with
  | nil => exact le_rfl
  | cons x L ih =>
    obtain ⟨d,c⟩ := x
    rw [terms,coeff]
    exact Nat.add_le_add (by simpa only [mul_one] using Nat.mul_le_mul_left c (C.small (n/d))) ih

theorem Twist.weights_formula (z : ℕ) (L : Rows) :
    C.weights z L = ∑ i ∈ Ioc 0 z, (terms C.part (z/i) L:ℝ)*C.value i*Λ i := by
  induction L with
  | nil => simp [weights,terms]
  | cons x L ih =>
    obtain ⟨d,c⟩ := x
    rw [weights,C.formula _ z (Nat.div_le_self ..),ih,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [Nat.div_div_eq_div_mul,mul_comm d i,←Nat.div_div_eq_div_mul,terms]
    push_cast
    ring

theorem Twist.weights_bound (z : ℕ) (L : Rows) :
    |C.weights z L| ≤ coeff L * log z := by
  induction L with
  | nil => simp [weights,coeff]
  | cons x L ih =>
    obtain ⟨d,c⟩ := x
    have hl : log (↑(z/d):ℝ) ≤ log z := by
      by_cases h : z/d=0
      · simpa [h] using log_natCast_nonneg z
      exact log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self z d)
    have hh := mul_le_mul_of_nonneg_left ((C.bound _).trans hl) (Nat.cast_nonneg (α:=ℝ) c)
    rw [weights,coeff,Nat.cast_add,add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) c)]
    exact hh

end A211384AP
#print axioms A211384AP.plain_formula
#print axioms A211384AP.plain_bound
#print axioms A211384AP.Twist.weights_formula
#print axioms A211384AP.Twist.weights_bound
#print axioms A211384AP.Twist.terms_bound
