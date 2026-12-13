import A211384ABCRadical

/-!
# Repeated predecessor factors at a prime square

If the term at the square is a prime power, its total exponent t is at
least two. A repeated factor of relative logarithmic size δ forces
t < 2/δ above the effective ABC threshold. A powerful predecessor
then leaves only the square of a prime.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

theorem prime_rad {r : ℕ} (hr : r.Prime) : radical r = r := by
  simp [radical,hr.primeFactors]

/-- A lower bound on the repeated part of any divisor of the predecessor
forces an upper bound on the *total* exponent, independently of its base. -/
theorem exponent {n x r t : ℕ} {δ η : ℝ} (hη : 0 < η) (hη' : η < 1/2)
    (hn : 1 < n) (hu : a n = a (n-1)+1)
    (ht : (heightThreshold η : ℝ) ≤ L (a n))
    (hr : r.Prime) (he : a n = r^t)
    (hx : x ∣ a (n-1)) (hh : δ*L (a n) ≤ L x - L (radical x)) :
    (δ-η)*t < 1 := by
  have h := loss hη hη' hn hu ht hx
  have ht' : 0 < t := by
    have hγ : n ≤ a n := increasing.id_le n
    by_contra! h
    rw [show t = 0 by omega,pow_zero] at he
    omega
  rw [he,rad_pow r ht',prime_rad hr,lpow] at h
  rw [he,lpow] at hh
  apply lt_of_mul_lt_mul_right _ (lpos hr.one_lt).le
  linarith

theorem square_divisor {n x r t : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (hn : 1 < n) (hu : a n = a (n-1)+1)
    (ht : (heightThreshold (δ/2) : ℝ) ≤ L (a n))
    (hr : r.Prime) (he : a n = r^t)
    (hx : x^2 ∣ a (n-1)) (hh : δ*L (a n) ≤ L x) :
    δ*t < 2 := by
  have hp := Nat.pos_of_dvd_of_pos hx (pos _ (by omega))
  have hx' : 0 < x := by by_contra! h; simp [show x = 0 by omega] at hp
  have h := exponent (δ:=δ) (η:=δ/2) (by linarith) (by linarith) hn hu ht hr he hx (by
    rw [rad_pow x (by decide : 0 < 2),lpow]
    norm_num
    linarith [rad_le hx'])
  linarith

/-- Powerful means that every prime dividing the number divides it at
least twice. The slightly weaker size condition suffices. -/
theorem low_radical {n r t : ℕ}
    (hn : 1 < n) (hu : a n = a (n-1)+1)
    (ht : (heightThreshold (1/6) : ℝ) ≤ L (a n))
    (hr : r.Prime) (he : a n = r^t)
    (hy : (radical (a (n-1)))^2 ≤ a (n-1)) : t < 3 := by
  have hp := pos (n-1) (by omega)
  by_contra! h
  have hh := loss_power (by norm_num : (0:ℝ) < 1/6) (by norm_num)
    hn hu ht (by omega : 0 < t) he
  rw [prime_rad hr] at hh
  have hl := (lmono (pow_pos (rad_pos hp) 2) hy).trans
    (lmono hp (by omega : a (n-1) ≤ a n))
  rw [lpow] at hl
  have hr' := mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ t by exact_mod_cast h) (lpos hr.one_lt).le
  have he' : L (a n) = t * L r := by rw [he,lpow]
  norm_num at hl
  linarith

theorem square_shape {p : ℕ} (hp : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hpow : IsPrimePow (a (p^2)))
    (ht : (heightThreshold (1/6) : ℝ) ≤ L (a (p^2)))
    (hy : (radical (a (p^2-1)))^2 ≤ a (p^2-1)) :
    (a p).Prime ∧ a (p^2) = (a p)^2 := by
  obtain ⟨r,t,hr,_,he⟩ := (isPrimePow_nat_iff _).mp hpow
  have h := low_radical (by nlinarith : 1 < p^2) hu ht hr he.symm hy
  obtain ⟨s,hs,hs'⟩ := (Nat.dvd_prime_pow hr).mp (show a p ∣ r^t by
    rw [he]; exact term_dvd (dvd_pow_self _ (by decide : 2 ≠ 0)))
  have hp' : p ≤ a p := increasing.id_le p
  have hl := increasing (show p < p^2 by nlinarith)
  have hs0 : s ≠ 0 := by intro h0; rw [h0,pow_zero] at hs'; omega
  have hst : s ≠ t := by intro hst; rw [hst,he] at hs'; omega
  rw [show s = 1 by omega,pow_one] at hs'
  rw [hs',← he,show t = 2 by omega]
  exact ⟨hr,rfl⟩

end A211384ABC
