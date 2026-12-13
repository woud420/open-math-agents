import A211384ABCSequence
import OAI.NumberTheory.ABC.Effective.Main

/-!
# Radical restrictions at unit steps of A211384

Uses the logarithmic inequality from OpenAI Math, revision
0a7d702ba75db81ba09de7600adeefcd637588c1. The height threshold is
kept symbolic. It is far beyond the reach of the finite checks.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

noncomputable def L (x : ℕ) : ℝ := Real.log (x : ℝ)

theorem lmul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : L (x*y) = L x + L y := by
  rw [L,L,L,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]

theorem lpow (x k : ℕ) : L (x^k) = k * L x := by
  simp only [L,Nat.cast_pow,Real.log_pow]

theorem lpos {x : ℕ} (hx : 1 < x) : 0 < L x :=
  Real.log_pos (by exact_mod_cast hx)

theorem lmono {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : L x ≤ L y :=
  Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)

theorem rad_dvd (n : ℕ) : radical n ∣ n := Nat.prod_primeFactors_dvd n

theorem rad_pos {n : ℕ} (hn : 0 < n) : 0 < radical n :=
  Nat.pos_of_dvd_of_pos (rad_dvd n) hn

theorem rad_le {n : ℕ} (hn : 0 < n) : L (radical n) ≤ L n :=
  lmono (rad_pos hn) (Nat.le_of_dvd hn (rad_dvd n))

theorem rad_pow (x : ℕ) {k : ℕ} (hk : 0 < k) : radical (x^k) = radical x := by
  simp only [radical,Nat.primeFactors_pow x hk.ne']

theorem rad_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    L (radical (x*y)) ≤ L (radical x) + L (radical y) := by
  rw [← lmul (rad_pos hx) (rad_pos hy)]
  apply lmono (rad_pos (Nat.mul_pos hx hy))
  have h : radical (x.gcd y) * radical (x*y) = radical x * radical y :=
    Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul x y id
  rw [← h]
  exact Nat.le_mul_of_pos_left _ (rad_pos (Nat.gcd_pos_of_pos_left y hx))

/-- A divisor can only lose repeated prime factors. -/
theorem loss_mono {x y : ℕ} (hy : 0 < y) (h : x ∣ y) :
    L x - L (radical x) ≤ L y - L (radical y) := by
  obtain ⟨k,rfl⟩ := h
  have hx := Nat.pos_of_mul_pos_right hy
  have hk := Nat.pos_of_mul_pos_left hy
  rw [lmul hx hk]
  linarith [rad_mul hx hk,rad_le hk]

/-- Above the explicit threshold, even a divisor of the predecessor must
satisfy the radical bound. This applies without a prime-power assumption. -/
theorem loss {n x : ℕ} {η : ℝ} (hη : 0 < η) (hη' : η < 1/2)
    (hn : 1 < n) (hu : a n = a (n-1)+1)
    (ht : (heightThreshold η : ℝ) ≤ L (a n)) (hx : x ∣ a (n-1)) :
    L x - L (radical x) < η*L (a n) + L (radical (a n)) := by
  have hp := pos (n-1) (by omega)
  have hc := pos n (by omega)
  have hb := log_radical_bound η hη hη' (a (n-1)) 1 (a n)
    hp (by decide) hu.symm (by simp) ht
  rw [mul_one] at hb
  change (1-η)*L (a n) < L (radical (a (n-1)*a n)) at hb
  have hl : L (a (n-1)) ≤ L (a n) := lmono hp (by omega)
  linarith [loss_mono hp hx, rad_mul hp hc]

theorem loss_power {n x m : ℕ} {η : ℝ} (hη : 0 < η) (hη' : η < 1/2)
    (hn : 1 < n) (hu : a n = a (n-1)+1)
    (ht : (heightThreshold η : ℝ) ≤ L (a n)) (hm : 0 < m) (he : a n = x^m) :
    (1-η)*L (a n) < L (radical (a (n-1))) + L (radical x) := by
  have hp := pos (n-1) (by omega)
  have hc := pos n (by omega)
  have hb := log_radical_bound η hη hη' (a (n-1)) 1 (a n)
    hp (by decide) hu.symm (by simp) ht
  rw [mul_one] at hb
  have hh := rad_mul hp hc
  rw [he,rad_pow x hm] at hh
  rw [he] at hb ⊢
  exact lt_of_lt_of_le hb hh

end A211384ABC
