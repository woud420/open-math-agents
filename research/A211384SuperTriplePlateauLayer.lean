import A211384SuperTriplePlateauRegion

/-!
# Iterating a prime-power estimate across a finite grid

Choose t in (m^j,2m^j] and use the estimate at t^k. The predecessor t^(k−1)
lies below the previous layer m^((j−1)k). The upper endpoint t^(k+φ(k)+3)
stays below a common ceiling. Each iteration costs a factor k+3
in the exponent of the growth inequality.
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}

variable {D : ℕ}

def Pullback : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ᶠ t : ℕ in atTop, t.Prime →
    a (t^k) ^ (k+3) ≤ a (t^(k-1)) * a (t^(k+k.totient+3))^(k+2)

def DenseIndices : Prop := ∀ D : ℕ, ∃ k : ℕ, 2 ≤ k ∧ D*(k.totient+3) < k

def level (k i : ℕ) := (2*k+i)*k

def top (k : ℕ) := (3*k+1)*(k+k.totient+3)

def expense (k : ℕ) : ℕ → ℕ
  | 0 => 4
  | i+1 => expense k i + (k+2)*(expense k i+1)

theorem expense_pos (k i : ℕ) : 0 < expense k i := by
  induction i with
  | zero => simp [expense]
  | succ i ih => rw [expense]; omega

theorem top_bound (hk : 2 ≤ k) :
    level k 0 * 3 + 2 ≤ top k * 2 := by
  unfold top level
  nlinarith

theorem room (hk : 2 ≤ k) (hs : 5*D*(k.totient+3) < k) :
    top k * D < level k k * (D+1) := by
  have hn := Nat.mul_lt_mul_of_pos_right hs (show 0 < k by omega)
  have h : top k ≤ level k k + 5*(k.totient+3)*k := by
    unfold level top
    nlinarith
  have hh := Nat.mul_le_mul_right D h
  unfold level at *
  nlinarith only [hn,hh,show 0 ≤ k^2 by positivity]

theorem combine {A B Y : ℕ} (h : A^(k+1) ≤ B*Y^k)
    (hs : B^(E+1) < Y^E) (hy : 0 < Y) :
    A^(E+k*(E+1)+1) < Y^(E+k*(E+1)) := by
  have hl := Nat.pow_le_pow_left h (E+1)
  rw [mul_pow, ←pow_mul, ←pow_mul, show (k+1)*(E+1)=E+k*(E+1)+1 by ring] at hl
  rw [pow_add Y]
  exact hl.trans_lt (Nat.mul_lt_mul_of_pos_right hs (pow_pos hy _))

theorem previous (hk : 2 ≤ k) (hm : 2^(k-1) ≤ m) (hl : 1 ≤ m)
    (ht : t ≤ 2*m^(2*k+(i+1))) :
    t^(k-1) ≤ m^(level k i) := by
  apply (Nat.pow_le_pow_left ht (k-1)).trans
  rw [mul_pow, ←pow_mul]
  apply (Nat.mul_le_mul_right _ hm).trans
  rw [← pow_succ']
  apply Nat.pow_le_pow_right hl
  unfold level
  have := Nat.sub_add_cancel (show 1 ≤ k by omega)
  nlinarith

theorem ceiling (hi : i+1 ≤ k) (hm : 2^(k+k.totient+3) ≤ m) (hl : 1 ≤ m)
    (ht : t ≤ 2*m^(2*k+(i+1))) :
    t^(k+k.totient+3) ≤ m^(top k) := by
  apply (Nat.pow_le_pow_left ht (k+k.totient+3)).trans
  rw [mul_pow, ←pow_mul]
  apply (Nat.mul_le_mul_right _ hm).trans
  rw [← pow_succ']
  apply Nat.pow_le_pow_right hl
  unfold top
  have := Nat.mul_le_mul_right (k+k.totient+3) (show 2*k+(i+1) ≤ 3*k by omega)
  nlinarith

theorem foundation (hk : 2 ≤ k) :
    ∀ᶠ m : ℕ in atTop, a (m^(level k 0))^5 < a (m^(top k))^4 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (all_large (by decide : 0 < 1))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 27] with m hn hm
  have ht : 0 < top k := by unfold top; positivity
  apply hN _ (hn.trans (Nat.le_self_pow ht.ne' _))
  rw [←pow_mul, ←pow_mul, one_pow, one_mul, mul_comm]
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < m) (top_bound hk))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (show (1+2)^6 ≤ m^2 by nlinarith)

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.foundation
#print axioms SuperGrowth.Triple.Plateau.previous
#print axioms SuperGrowth.Triple.Plateau.ceiling
