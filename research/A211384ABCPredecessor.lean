import A211384ABCSquare

/-!
# Perfect-power predecessors at composite unit steps

When a(n) is a prime power, every nontrivial proper divisor of n gives a
distinct intermediate exponent. In the low-radical case there is room for
only one such exponent, so n must be a prime square. A predecessor which
is a perfect power can be excluded outright above the same threshold.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

private theorem intermediate {d n r t : ℕ} (hr : r.Prime)
    (he : a n = r^t) (hd : d ∣ n) (hd' : 1 < d) (hlt : d < n) :
    ∃ s : ℕ, 0 < s ∧ s < t ∧ a d = r^s := by
  obtain ⟨s,hs,hs'⟩ := (Nat.dvd_prime_pow hr).mp
    (show a d ∣ r^t by rw [← he]; exact term_dvd hd)
  refine ⟨s,?_,?_,hs'⟩
  · have hh : d ≤ a d := increasing.id_le d
    by_contra! ht
    rw [show s = 0 by omega,pow_zero] at hs'
    omega
  · have hh := increasing hlt
    rw [hs',he] at hh
    exact (Nat.pow_lt_pow_iff_right hr.one_lt).mp hh

theorem square_index {n r t : ℕ}
    (hn : 1 < n) (hc : ¬ n.Prime) (hu : a n = a (n-1)+1)
    (ht : (heightThreshold (1/6) : ℝ) ≤ L (a n))
    (hr : r.Prime) (he : a n = r^t) (hy : (radical (a (n-1)))^2 ≤ a (n-1)) :
    t = 2 ∧ ∃ p : ℕ, p.Prime ∧ n = p^2 ∧ a p = r := by
  have hlt := low_radical hn hu ht hr he hy
  have unique (d : ℕ) (hd : d ∣ n) (hl : 1 < d) (hu' : d < n) : a d = r := by
    obtain ⟨s,hpos,hs,ha⟩ := intermediate hr he hd hl hu'
    rwa [show s = 1 by omega,pow_one] at ha
  obtain ⟨p,hp,hp',hpn⟩ := Nat.exists_dvd_of_not_prime2 hn hc
  obtain ⟨s,hs,hs',_⟩ := intermediate hr he hp hp' hpn
  refine ⟨by omega,p,?_,?_,unique p hp hp' hpn⟩
  · by_contra h
    obtain ⟨d,hd,hd',hdp⟩ := Nat.exists_dvd_of_not_prime2 hp' h
    exact (increasing hdp).ne ((unique d (hd.trans hp) hd' (hdp.trans hpn)).trans
      (unique p hp hp' hpn).symm)
  · obtain ⟨q,hq⟩ := hp
    have hq' : q < n := by
      have hq0 : 0 < q := Nat.pos_of_mul_pos_left (by omega : 0 < p*q)
      nlinarith
    have hq1 : 1 < q := by nlinarith
    have huq := unique q (by rw [hq]; exact dvd_mul_left ..) hq1 hq'
    have hup := unique p (by rw [hq]; exact dvd_mul_right ..) hp' hpn
    have : p = q := increasing.injective (hup.trans huq.symm)
    rw [hq,sq,this]

private theorem not_adjacent_squares {x y : ℕ} (hy : 0 < y)
    (h : x^2 = y^2+1) : False := by
  have hxy : y < x := by nlinarith
  nlinarith [Nat.pow_le_pow_left (show y+1 ≤ x by omega) 2]

theorem not_power {n x k : ℕ}
    (hn : 1 < n) (hc : ¬ n.Prime) (hu : a n = a (n-1)+1)
    (ht : (heightThreshold (1/6) : ℝ) ≤ L (a n))
    (hpow : IsPrimePow (a n)) (hk : 2 ≤ k) : a (n-1) ≠ x^k := by
  intro hx
  obtain ⟨r,t,hr,_,he⟩ := (isPrimePow_nat_iff _).mp hpow
  have hx0 : 0 < x := Nat.pos_of_ne_zero (fun h => by
    have hh := pos (n-1) (by omega)
    rw [hx,h,zero_pow (by omega : k ≠ 0)] at hh
    omega)
  have hy : radical (a (n-1))^2 ≤ a (n-1) := by
    rw [hx,rad_pow x (by omega : 0 < k)]
    exact (Nat.pow_le_pow_left (Nat.le_of_dvd hx0 (rad_dvd _)) 2).trans
      (Nat.pow_le_pow_right hx0 hk)
  obtain ⟨rfl',_⟩ := square_index hn hc hu ht hr he.symm hy
  rw [rfl'] at he
  by_cases hk2 : k = 2
  · rw [hk2] at hx
    exact not_adjacent_squares hx0 (he.trans (hu.trans (congrArg (·+1) hx)))
  have hh := loss_power (by norm_num : (0:ℝ) < 1/6) (by norm_num)
    hn hu ht (by decide : 0 < 2) he.symm
  rw [hx,rad_pow x (by omega : 0 < k),prime_rad hr] at hh
  have hr' : L (a n) = 2 * L r := by rw [← he,lpow]; norm_num
  have hx' : 3 * L x ≤ L (a n) := by
    have h := lmono (pow_pos hx0 3)
      ((Nat.pow_le_pow_right hx0 (by omega : 3 ≤ k)).trans (by omega : x^k ≤ a n))
    rw [lpow] at h
    norm_num at h
    exact h
  linarith only [hh,hr',hx',rad_le hx0]

open Filter in
theorem eventually_not_power :
    ∀ᶠ n : ℕ in atTop, ¬ n.Prime → a n = a (n-1)+1 → IsPrimePow (a n) →
      ∀ x k : ℕ, 2 ≤ k → a (n-1) ≠ x^k := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (heightThreshold (1/6) : ℝ)),
    eventually_gt_atTop 1] with n ht hn hc hu hpow x k hk
  exact not_power hn hc hu (le_trans ht (lmono (by omega) (increasing.id_le n))) hpow hk

end A211384ABC
