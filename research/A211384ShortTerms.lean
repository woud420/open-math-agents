import A211384DilationMany47

/-!
# Combining Chebyshev weights at selected denominators
-/
noncomputable section
namespace A211384Short
open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

abbrev Rows := List (ℕ × ℕ)

def point (n : ℕ) := n + n/30 - (n/2+n/3+n/5)

theorem point_le (n : ℕ) : point n ≤ 1 := by unfold point;omega

def dots (n : ℕ) : Rows → ℕ
  | [] => 0
  | (d,c)::L => c*point (n/d) + dots n L

def coeff : Rows → ℕ
  | [] => 0
  | (_,c)::L => c + coeff L

def size (A : ℕ) : Rows → ℕ
  | [] => 0
  | (d,c)::L => c*(A/d) + size A L

def valid (A : ℕ) : Rows → Bool
  | [] => true
  | (d,_)::L => decide (d∣A ∧ (17∣d ∨ 19∣d)) && valid A L

theorem dots_le (n : ℕ) (L : Rows) : dots n L ≤ coeff L := by
  induction L with
  | nil => exact le_rfl
  | cons x L ih =>
    obtain ⟨d,c⟩ := x
    rw [dots,coeff]
    exact Nat.add_le_add (by simpa only [mul_one] using Nat.mul_le_mul_left c (point_le (n/d))) ih

theorem dots_same {A n m : ℕ} {L : Rows} (h : valid A L)
    (h₁ : n/17=m/17) (h₂ : n/19=m/19) : dots n L=dots m L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨d,c⟩ := x
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    have hs : n/d=m/d := by
      rcases h.1.2 with ⟨r,rfl⟩|⟨r,rfl⟩ <;>
        rw [←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul] <;> first | rw [h₁] | rw [h₂]
    rw [dots,dots,hs,ih h.2]

theorem point_cast (n : ℕ) :
    (point n : ℝ) = (n:ℝ) - ↑(n/2) - ↑(n/3) - ↑(n/5) + ↑(n/30) := by
  unfold point
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem weight_dots (m z : ℕ) (h : 30*m ≤ z) :
    weight m = ∑ i ∈ Ioc 0 z, (point (30*m/i) : ℝ) * Λ i := by
  rw [weight, fac_sum _ z h,fac_sum _ z (by omega),fac_sum _ z (by omega),
    fac_sum _ z (by omega),fac_sum _ z (by omega),
    ←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have aux (b j : ℕ) (hb : 0 < b) (hj : 30=b*j) : 30*m/i/b=j*m/i := by
    rw [Nat.div_div_eq_div_mul,mul_comm i,←Nat.div_div_eq_div_mul,hj,mul_assoc,
      Nat.mul_div_cancel_left _ hb]
  rw [point_cast,aux 2 15 (by decide) (by decide),aux 3 10 (by decide) (by decide),
    aux 5 6 (by decide) (by decide),aux 30 1 (by decide) (by decide),one_mul]
  ring

end A211384Short
#print axioms A211384Short.dots_same
#print axioms A211384Short.weight_dots
