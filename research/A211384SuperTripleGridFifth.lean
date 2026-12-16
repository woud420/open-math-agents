import A211384SuperTripleGridIncompatible

/-!
# A second geometric progression follows from convexity at powers of five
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


variable {b c s : ℕ}


variable {a' : ℝ}

/-- The second difference along powers of 5. -/
noncomputable def H (i : ℕ) := curve 5 (5^i)

/-- The third difference along powers of 5. -/
noncomputable def V (i : ℕ) := H (i+1) - H i

theorem H_move (i : ℕ) :
    row 5 (5^(i+1)) = row 5 (5^i) + H i := by
  unfold H curve
  rw [pow_succ']
  ring

theorem H_limit (h : Tail 3 s) (k : ℕ)
    (hi : ∀ i, k≤ i → H k ≤ H i) :
    H k ≤ 4*curve 3 s := by
  by_contra! he
  let A := H k - 4*curve 3 s
  have ha : 0<A := sub_pos.mpr he
  let L₀ := row 3 (3^(2*k)*s) + row 3 (3^(2*k+1)*s) - row 5 (5^k)
  obtain ⟨t,ht⟩ := exists_nat_gt (L₀/A)
  have h₀ := (div_lt_iff₀ ha).mp ht
  have h₁ : ∀ j, 0≤f (3^(2*(k+j))*s) - f (5^(k+j)) := by
    intro j
    have h₂ : 5^(k+j)≤3^(2*(k+j))*s := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (by decide : 5≤(3:ℕ)^2) _).trans
        (Nat.le_mul_of_pos_right _ h.start)
    exact sub_nonneg.mpr (f_mono (by positivity) h₂)
  let W (j : ℕ) := f (3^(2*(k+j))*s) - f (5^(k+j))
  have h₂ (j : ℕ) : W (j+1)-W j ≤ L₀ - j*A := by
    have h₃ := h.exact_step (2*k) (2*j)
    have h₄ := h.exact_step (2*k+1) (2*j)
    have h₅ : row 5 (5^k)+j*H k ≤ row 5 (5^(k+j)) := by
      clear h₃ h₄
      induction j with
      | zero => simp
      | succ j ih =>
        rw [←Nat.add_assoc,H_move,Nat.cast_succ]
        linarith only [ih,hi (k+j) (by omega)]
    have h₆ : W (j+1)-W j = row 3 (3^(2*k+2*j)*s) + row 3 (3^(2*k+1+2*j)*s) -
        row 5 (5^(k+j)) := by
      unfold W row
      rw [show 2*k+1+2*j=2*k+2*j+1 by omega,
        show 2*(k+(j+1))=2*k+2*j+1+1 by omega,
        show 2*(k+j)=2*k+2*j by omega,show k+(j+1)=k+j+1 by omega]
      simp only [pow_succ',mul_assoc]
      ring
    push_cast at h₃ h₄
    unfold L₀ A
    linarith only [h₃,h₄,h₅,h₆]
  let e := t*A-L₀
  have he' : 0<e := sub_pos.mpr h₀
  obtain ⟨n,hn⟩ := exists_nat_gt (W t/e)
  have h₃ : ∀ n : ℕ, W (t+n) ≤ W t - n*e := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h₄ := h₂ (t+n)
      rw [Nat.cast_add] at h₄
      rw [Nat.cast_succ,←Nat.add_assoc]
      unfold e at ih ⊢
      linarith only [h₄,ih,mul_nonneg (Nat.cast_nonneg n) ha.le]
  exact (h₁ (t+n)).not_gt ((h₃ n).trans_lt (sub_neg.mpr ((div_lt_iff₀ he').mp hn)))

theorem H_positive (k : ℕ) : ∃ i, k≤ i ∧ 0<H i := by
  by_contra! he
  have h₀ : ∀ j, k≤j → row 5 (5^j) ≤ row 5 (5^k) := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      rw [H_move]
      linarith only [ih,he _ hj]
  obtain ⟨t,ht⟩ := eventually_atTop.mp (above_two (Q 5 (5^k)) 5 1 (by decide) (by decide))
  let j := k+t
  have h₁ := h₀ j (by unfold j;omega)
  rw [row_log (by decide) (by positivity),row_log (by decide) (by positivity)] at h₁
  have h₂ := L_le (Q_pos (by decide) (by positivity)) (Q_pos (by decide) (by positivity)) h₁
  have h₃ := Nat.mul_le_mul_right (a (5^j)) h₂
  rw [mul_Q] at h₃
  exact (ht (5^j) ((show t≤j by unfold j;omega).trans (Nat.lt_pow_self (by decide : 1<5)).le)
    (5*5^j) (by omega)).not_ge h₃


theorem Fifth_tail (h : Tail 3 s) (k : ℕ) (hv : ∀ j, k≤j → V j ≤ V (j+1))
    (hh : ∀ j, k≤j → H j ≤ H (j+1)) :
    ∃ j, k≤j ∧ 0<H j ∧ ∀ i, H (i+j) = H j := by
  have h₁ : ∀ j, k≤j → H j ≤ 4*curve 3 s := by
    intro j hj
    apply H_limit h
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact ih.trans (hh i (hj.trans hi))
  have h₂ : ∀ j, k≤j → H (j+1) ≤ H j := by
    intro j hj
    by_contra! he
    have hp : 0<V j := sub_pos.mpr he
    obtain ⟨n,hn⟩ := exists_nat_gt ((4*curve 3 s-H j)/V j)
    have h₃ : ∀ i, V j ≤ V (j+i) := by
      intro i
      induction i with
      | zero => exact le_rfl
      | succ i ih => exact ih.trans (hv (j+i) (by omega))
    have h₄ : ∀ i, H j + i*V j ≤ H (j+i) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have h₅ := h₃ i
        have h₆ : V (j+i) = H (j+(i+1))-H (j+i) := rfl
        rw [Nat.cast_succ]
        linarith only [h₅,h₆,ih]
    linarith only [(div_lt_iff₀ hp).mp hn,h₄ n,h₁ (j+n) (by omega)]
  obtain ⟨j,hj,hp⟩ := H_positive k
  refine ⟨j,hj,hp,fun i => ?_⟩
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show i+1+j=i+j+1 by omega]
    exact (le_antisymm (h₂ (i+j) (by omega)) (hh (i+j) (by omega))).trans ih

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.H_limit
#print axioms SuperGrowth.Triple.Uniform.Grid.H_positive
#print axioms SuperGrowth.Triple.Uniform.Grid.Fifth_tail
