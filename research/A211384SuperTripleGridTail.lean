import A211384SuperTripleGridFive

/-!
# Fixed curvature on a smooth grid forces fixed curvature on all multiples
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

noncomputable def row (b n : ℕ) := f (b*n) - f n

noncomputable def curve (b n : ℕ) := row b (b*n) - row b n

structure Tail (b s : ℕ) : Prop where
  pos : 1<b
  start : 0<s
  flat : ∀ i, curve b (b^i*s) = curve b s
  growth : ∀ x, 0<x → ∀ i, curve b (b^i*s) ≤ curve b (b^i*s*x)
  inc : ∀ x, 0<x → ∀ i, curve b (b^i*s*x) ≤ curve b (b^(i+1)*s*x)

theorem Tail.step (h : Tail b s) (hx : 0<x) (i k : ℕ) :
    row b (b^i*s*x) + k * curve b (b^i*s*x) ≤ row b (b^(i+k)*s*x) := by
  have hh : ∀ j, curve b (b^i*s*x) ≤ curve b (b^(i+j)*s*x) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (h.inc _ hx _)
  induction k with
  | zero => simp
  | succ k ih =>
    have hg := hh k
    rw [show i+(k+1)=i+k+1 by omega,pow_succ',Nat.cast_succ,mul_assoc b, mul_assoc b]
    have h₀ : row b (b*(b^(i+k)*s*x)) = row b (b^(i+k)*s*x) + curve b (b^(i+k)*s*x) := by
      unfold curve
      ring
    rw [h₀]
    linarith only [ih,hg]

theorem Tail.exact_step (h : Tail b s) (i k : ℕ) :
    row b (b^(i+k)*s) = row b (b^i*s) + k * curve b s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hg := h.flat (i+k)
    unfold curve at hg ih ⊢
    rw [show i+(k+1)=i+k+1 by omega,pow_succ',Nat.cast_succ,mul_assoc b]
    linarith only [ih,hg]

theorem Tail.equal (h : Tail b s) (hx : 0<x) (i : ℕ) :
    curve b (b^i*s*x) = curve b s := by
  apply le_antisymm _ ((h.flat i).symm.le.trans (h.growth x hx i))
  by_contra! hh
  let A := curve b (b^i*s*x) - curve b s
  have ha : 0<A := sub_pos.mpr hh
  let j := i+x
  let L₀ := row b (b^j*s) - row b (b^i*s*x)
  obtain ⟨t,ht⟩ := exists_nat_gt (L₀/A)
  have h₀ := (div_lt_iff₀ ha).mp ht
  have h₁ : ∀ k, 0<f (b^(j+k)*s)-f (b^(i+k)*s*x) := by
    intro k
    have hb : 0<b := by have := h.pos;omega
    have hs := h.start
    have h₂ : b^(i+k)*s*x < b^(j+k)*s := by
      rw [show j+k=i+k+x by unfold j;omega,pow_add b (i+k),mul_right_comm _ (b^x)]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_self h.pos) (by positivity)
    unfold f L
    exact sub_pos.mpr (Real.log_lt_log (by exact_mod_cast apos (by positivity : 0<b^(i+k)*s*x))
      (by exact_mod_cast increasing h₂))
  let W (k : ℕ) := f (b^(j+k)*s)-f (b^(i+k)*s*x)
  have h₂ (k : ℕ) : W (k+1)-W k ≤ L₀ - k*A := by
    have h₃ := h.step hx i k
    have h₄ := h.exact_step j k
    unfold W L₀ A
    rw [show i+(k+1)=i+k+1 by omega,show j+(k+1)=j+k+1 by omega,pow_succ',pow_succ',
      mul_assoc b (b^(j+k)),mul_assoc b (b^(i+k)),mul_assoc b (b^(i+k)*s)]
    unfold row at h₃ h₄ ⊢
    linarith only [h₃,h₄]
  let e := t*A-L₀
  have he : 0<e := sub_pos.mpr h₀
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
  exact (h₁ (t+n)).not_ge ((h₃ n).trans (sub_nonpos.mpr ((div_lt_iff₀ he).mp hn).le))

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.Tail.equal
