import A211384SuperTripleGridInterval

/-!
# Comparing second differences on consecutive powers of three
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Narrow
variable {u v m n k D : ℕ}


variable {w X Y Z i j : ℕ}


noncomputable def S (i : ℕ) := R (i+1)-R i

/-- The third difference of log a along pure powers of three. -/
noncomputable def U (i : ℕ) := S (i+1)-S i

/-- It suffices that positive third differences persist when stepping forward. -/
def Convex (N t : ℕ) : Prop :=
  ∀ i, t≤ i → 3^(i+4)<N → U i ≤ U (i+1)

theorem Convex.carry (h : Convex N t) (hi : t≤ i) (hj : i≤j) (ht : 3^(j+3)<N) :
    U i ≤ U j := by
  induction j,hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    exact (ih ((Nat.pow_le_pow_right (by decide) (by omega : j+3≤j+1+3)).trans_lt ht)).trans
      (h j (hi.trans hj) ht)

theorem Convex.growth (h : Convex N t) (hi : t≤ i) (ht : 3^(i+k+2)<N) :
    S i + k*U i ≤ S (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := ih ((Nat.pow_le_pow_right (by decide) (by omega : i+k+2≤ i+(k+1)+2)).trans_lt ht)
    have h₂ := h.carry hi (by omega : i≤ i+k)
      ((Nat.pow_le_pow_right (by decide) (by omega : i+k+3≤ i+(k+1)+2)).trans_lt ht)
    have h₃ : U (i+k) = S (i+(k+1)) - S (i+k) := rfl
    rw [Nat.cast_succ]
    linarith only [h₁,h₂,h₃]

theorem Convex.shift (h : Convex N t) (hi : t≤ i) (ht : 3^(i+j+k+2)<N) :
    S (i+j)+S (i+k) ≤ S i+S (i+j+k) := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    have h₁ := ih ((Nat.pow_le_pow_right (by decide)
      (by omega : i+j+k+2≤ i+j+(k+1)+2)).trans_lt ht)
    have h₂ := h.carry (by omega : t≤ i+k) (by omega : i+k≤ i+j+k)
      ((Nat.pow_le_pow_right (by decide) (by omega : i+j+k+3≤ i+j+(k+1)+2)).trans_lt ht)
    unfold U at h₂
    rw [←Nat.add_assoc,←Nat.add_assoc]
    linarith only [h₁,h₂]

open Finset

theorem sum_S (k m : ℕ) : ∑ i ∈ range m, S (k+i) = R (k+m)-R k := by
  simpa only [S,add_assoc,add_zero] using sum_range_sub (fun i => R (k+i)) m

theorem Convex.doubleSlope (h : Convex N t) (hu : 0≤U i) (hi : t≤ i) (ht : 3^(i+2*k+1)<N) :
    4*R (i+k) ≤ R (i+2*k) + 3*R i + 2*k*S i := by
  have h₀ : ∀ j ∈ range k, 2*S (i+j) ≤ S i + S (i+2*j) := by
    intro j hj
    have hj' := mem_range.mp hj
    have h₁ := h.shift hi
      ((Nat.pow_le_pow_right (by decide) (by omega : i+j+j+2≤ i+2*k+1)).trans_lt ht)
    rw [show i+j+j=i+2*j by omega] at h₁
    linarith only [h₁]
  have he : ∀ j ∈ range k, 4*S (i+j) + U i ≤ 2*S i + (R (i+2*(j+1)) - R (i+2*j)) := by
    intro j hj
    have hj' := mem_range.mp hj
    have h₁ := h.shift hi
      ((Nat.pow_le_pow_right (by decide) (by omega : i+j+(j+1)+2≤ i+2*k+1)).trans_lt ht)
    have h₃ := h.carry hi (by omega : i≤ i+j)
      ((Nat.pow_le_pow_right (by decide) (by omega : i+j+3≤ i+2*k+1)).trans_lt ht)
    rw [show i+j+(j+1)=i+2*j+1 by omega,←Nat.add_assoc] at h₁
    have h₄ : S (i+2*j)+S (i+2*j+1) = R (i+2*(j+1)) - R (i+2*j) := by
      unfold S
      rw [show i+2*(j+1)=i+2*j+1+1 by omega]
      ring
    have h₅ : U (i+j) = S (i+j+1)-S (i+j) := rfl
    linarith only [h₀ j hj,h₁,h₃,h₄,h₅]
  have h₆ := sum_le_sum he
  have h₇ : ∑ j ∈ range k, (R (i+2*(j+1)) - R (i+2*j)) = R (i+2*k)-R i := by
    simpa only [mul_zero,add_zero] using sum_range_sub (fun j => R (i+2*j)) k
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_S,h₇,sum_const,sum_const,
    card_range,nsmul_eq_mul,nsmul_eq_mul] at h₆
  have h₈ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hu
  linarith only [h₆,h₈]

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.Convex.doubleSlope
