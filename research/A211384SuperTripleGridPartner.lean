import A211384SuperTripleGridDense

/-!
# An integral scaling exponent from only the 3 and 5 directions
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

variable {α β X' Y' : ℝ}

def Partner (b x s : ℕ) := ∀ n, 0<n → curve x (s*n) ≤ curve x (b*(s*n))

theorem Partner.row_mul (h : Partner b x s) (hn : 0<n) :
    2 * row b (s*(n*x)) ≤ row b (s*n) + row b (s*(n*x*x)) := by
  have h₀ := h n hn
  unfold curve row at *
  simp only [mul_comm,mul_left_comm] at h₀ ⊢
  linarith only [h₀]

theorem Partner.row_pow (h : Partner b x s) (hx : 0<x) (hn : 0<n) (k : ℕ) :
    k * (row b (s*(n*x))-row b (s*n)) ≤ row b (s*(n*x^k))-row b (s*n) := by
  have h₀ : ∀ j, row b (s*(n*x))-row b (s*n) ≤
      row b (s*(n*x^(j+1)))-row b (s*(n*x^j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h₁ := h.row_mul (by positivity : 0<n*x^j)
      rw [show n*x^j*x*x = n*x^(j+1+1) by ring,show n*x^j*x = n*x^(j+1) by ring] at h₁
      linarith only [ih,h₁]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    linarith only [ih,h₀ k]

theorem Tail.upper_cell {c' : ℝ} (h : Tail b s) (g : Partner b x s) (hx : 0<x) (hn : 0<n)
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


theorem Tail.shift_hi (h : Tail b s) (g : Partner b c s) (hx : 0<x) (hc : 0<c)
    (hs : curve b s = L b*α) (ha : 0<α) (i : ℕ) :
    row b (s*(x*c^i)) ≤ row b (s*x) + L (c^i)*α := by
  induction i with
  | zero => simp [L]
  | succ i ih =>
    have h₁ := h.upper_cell g hc (by positivity : 0<x*c^i) hs ha
    rw [pow_succ,L_mul (by positivity) hc,←mul_assoc x]
    linarith only [h₁,ih]

theorem Tail.shift_lo (h : Tail b s) (g : Partner b c s) (hx : 0<x)
    (hb : b.Prime) (hc : c.Prime) (hne : b≠c) (hs : curve b s = L b*α) (ha : 0<α) :
    row b s + L x*α ≤ row b (s*x) := by
  by_contra! he
  let e := (row b s + L x*α - row b (s*x))/α
  have he' : 0<e := div_pos (sub_pos.mpr he) ha
  obtain ⟨i,j,hl,hu⟩ := (prime_independent hb hc hne).interval (L_pos hb.one_lt)
    (L_pos hc.one_lt) (show L x-e<L x by linarith)
  rw [←L_pow,←L_pow] at hl hu
  have h₁ : b^i≤x*c^j := L_le (Nat.pow_pos hb.pos) (Nat.mul_pos hx (Nat.pow_pos hc.pos))
    (by rw [L_mul hx (Nat.pow_pos hc.pos)];linarith only [hu])
  have h₂ := h.mono (Nat.pow_pos hb.pos) h₁
  have h₃ := h.move (by decide : 0<1) i
  rw [one_mul,mul_one,hs] at h₃
  have h₄ := h.shift_hi g hx hc.pos hs ha j
  have h₅ := mul_lt_mul_of_pos_right hl ha
  rw [L_pow] at h₅
  have h₆ : e*α=row b s + L x*α - row b (s*x) := div_mul_cancel₀ _ ha.ne'
  linarith only [h₂,h₃,h₄,h₅,h₆]

theorem Tail.exact (h : Tail b s) (g : Partner b c s) (hx : 0<x)
    (hb : b.Prime) (hc : c.Prime) (hne : b≠c) (hs : curve b s = L b*α) (ha : 0<α) :
    row b (s*x) = row b s + L x*α := by
  refine le_antisymm ?_ (h.shift_lo g hx hb hc hne hs ha)
  by_contra! he
  let e := (row b (s*x) - (row b s + L x*α))/α
  have he' : 0<e := div_pos (sub_pos.mpr he) ha
  obtain ⟨j,i,hl,hu⟩ := (prime_independent hc hb (Ne.symm hne)).interval (L_pos hc.one_lt)
    (L_pos hb.one_lt) (show L x<L x+e by linarith)
  rw [←L_pow,←L_pow] at hl hu
  have h₁ : x*b^i≤c^j := L_le (Nat.mul_pos hx (Nat.pow_pos hb.pos)) (Nat.pow_pos hc.pos)
    (by rw [L_mul hx (Nat.pow_pos hb.pos)];linarith only [hl])
  have h₂ := h.mono (Nat.mul_pos hx (Nat.pow_pos hb.pos)) h₁
  rw [h.move hx,hs] at h₂
  have h₃ := h.shift_hi g (by decide : 0<1) hc.pos hs ha j
  rw [one_mul,mul_one] at h₃
  have h₄ := mul_lt_mul_of_pos_right hu ha
  rw [L_pow b] at h₄
  have h₅ : e*α=row b (s*x) - (row b s + L x*α) := div_mul_cancel₀ _ ha.ne'
  linarith only [h₂,h₃,h₄,h₅]

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.Tail.exact
