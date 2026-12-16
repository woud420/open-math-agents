import A211384SuperTripleGridTail

/-!
# Exact scaling from monotonicity of the second differences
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


def Good (b s : ℕ) := ∀ n x, 0<n → 0<x →
  curve b (s*n) ≤ curve b (s*n*x) ∧
  curve x (s*n) ≤ curve x (b*(s*n))

theorem Tail.move (h : Tail b s) (hx : 0<x) (k : ℕ) :
    row b (s*(x*b^k)) = row b (s*x) + k * curve b s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₀ := h.equal hx k
    rw [show b^k*s*x=s*(x*b^k) by ring] at h₀
    unfold curve at h₀ ih ⊢
    rw [show s*(x*b^(k+1))=b*(s*(x*b^k)) by ring,Nat.cast_succ]
    linarith only [h₀,ih]

theorem Tail.mono (h : Tail b s) (hx : 0<x) (ho : x≤y) : row b (s*x) ≤ row b (s*y) := by
  have hy := hx.trans_le ho
  have hb : 0<b := by have := h.pos;omega
  have hs := h.start
  by_contra! he
  have ha := sub_pos.mpr he
  obtain ⟨n,hn⟩ := exists_nat_gt ((f (s*y)-f (s*x))/(row b (s*x)-row b (s*y)))
  have h₀ := (div_lt_iff₀ ha).mp hn
  have h₁ (k : ℕ) : f (s*(y*b^k))-f (s*(x*b^k)) =
      f (s*y)-f (s*x) - k*(row b (s*x)-row b (s*y)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₂ := h.move hx k
      have h₃ := h.move hy k
      rw [show s*(x*b^(k+1))=b*(s*(x*b^k)) by ring,show s*(y*b^(k+1))=b*(s*(y*b^k)) by ring,
        Nat.cast_succ]
      unfold row at h₂ h₃ ih ⊢
      linarith only [h₂,h₃,ih]
  have h₂ := f_mono (by positivity : 0<s*(x*b^n))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ho))
  linarith only [h₀,h₁ n,h₂]

theorem Good.row_mul (h : Good b s) (hx : 0<x) (hn : 0<n) :
    2 * row b (s*(n*x)) ≤ row b (s*n) + row b (s*(n*x*x)) := by
  have h₀ := (h n x hn hx).2
  unfold curve row at *
  simp only [mul_comm,mul_left_comm] at h₀ ⊢
  linarith only [h₀]

theorem Good.row_pow (h : Good b s) (hx : 0<x) (hn : 0<n) (k : ℕ) :
    k * (row b (s*(n*x))-row b (s*n)) ≤ row b (s*(n*x^k))-row b (s*n) := by
  have h₀ : ∀ j, row b (s*(n*x))-row b (s*n) ≤
      row b (s*(n*x^(j+1)))-row b (s*(n*x^j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h₁ := h.row_mul hx (by positivity : 0<n*x^j)
      rw [show n*x^j*x*x = n*x^(j+1+1) by ring,show n*x^j*x = n*x^(j+1) by ring] at h₁
      linarith only [ih,h₁]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    linarith only [ih,h₀ k]

theorem L_pow (x k : ℕ) : L (x^k) = k * L x := by
  unfold L
  rw [Nat.cast_pow,Real.log_pow]

theorem L_pos (h : 1<x) : 0<L x := Real.log_pos (by exact_mod_cast h)

theorem Tail.upper {c' : ℝ} (h : Tail b s) (g : Good b s) (hx : 0<x) (hn : 0<n)
    (hs : curve b s = L b*c') (hc : 0<c') :
    row b (s*(n*x)) - row b (s*n) ≤ L x*c' := by
  by_contra! he
  have hp := sub_pos.mpr he
  obtain ⟨k,hk⟩ := exists_nat_gt ((L b*c')/(row b (s*(n*x))-row b (s*n)-L x*c'))
  let j := Nat.log b (x^k)
  have hj := Nat.lt_pow_succ_log_self h.pos (x^k)
  have h₁ := g.row_pow hx hn k
  have h₂ := h.mono (Nat.mul_pos hn (Nat.pow_pos hx)) (Nat.mul_le_mul_left n hj.le)
  rw [h.move hn,hs] at h₂
  have h₃ := L_mono (Nat.pow_pos (by have := h.pos;omega : 0<b) (n:=j))
    (Nat.pow_log_le_self b (show x^k≠0 by positivity))
  rw [L_pow,L_pow] at h₃
  have h₄ := mul_le_mul_of_nonneg_right h₃ hc.le
  change row b _ ≤ row b (s*n) + ((j+1:ℕ):ℝ)*(L b*c') at h₂
  rw [Nat.cast_succ] at h₂
  linarith only [h₁,h₂,h₄,(div_lt_iff₀ hp).mp hk]

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.Tail.upper
