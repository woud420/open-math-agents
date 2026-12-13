import A211384ABCCommonCube
import A211384BoxUpper

/-!
# Size obstruction to consecutive quotients

If a(n) is a prime power and U=V+1 then the two terms at q−p
and k−1 cannot share a factor larger than 150 p^(3/2). This
controls every common divisor of the indices by superpolynomial growth.
-/

namespace A211384Bridge.TwoPrimes
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter
set_option maxHeartbeats 1600000

theorem power_size {p U m : ℕ} (hu : 1<U) (hpm : a p=U^m) :
    m^2 ≤ 22500*p^3 := by
  have h₀ := A211384BoxUpper.growth p
  unfold A211384BoxUpper.L at h₀
  rw [hpm,Nat.cast_pow,Real.log_pow] at h₀
  have h₁ : (2:ℝ)/3 ≤ Real.log U :=
    le_trans (by linarith [Real.log_two_gt_d9] : (2:ℝ)/3 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) (by exact_mod_cast hu : (2:ℝ)≤U))
  have h₂ : (m:ℝ) ≤ 150*A211384BoxUpper.w p := by
    linarith only [h₀,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg m)]
  have h₃ := pow_le_pow_left₀ (Nat.cast_nonneg m) h₂ 2
  rw [mul_pow,A211384BoxUpper.w2] at h₃
  norm_num at h₃
  exact_mod_cast h₃

theorem common_size {p q k n U V r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp₃ : 3≤p) (hq₃ : 3≤q) (hk : 2≤k)
    (hn : n=k*p) (hn' : n-1=(k-1)*q)
    (hu : a n=a (n-1)+1) (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (he : U=V+1) (hr : r.Prime) (has : a n=r^s) :
    (a (q-p)).gcd (a (k-1)) ^ 2 ≤ 22500*p^3 := by
  obtain ⟨m,hm,hpm,_,_,_,hd⟩ := cube hp hq hp₃ hq₃ hk hn hn' hu ha hb he hr has
  have : 1<U := by
    have htn : 1<n := by rw [hn];exact hp.one_lt.trans_le (Nat.le_mul_of_pos_left p (by omega))
    have hv := Nat.pos_of_mul_pos_left (show 0<a q*V by rw [←hb]; exact pos _ (by omega))
    omega
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd hm hd) 2).trans (power_size this hpm)

theorem small_gcd (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q k n U V r s : ℕ, p.Prime → q.Prime → 2≤k →
      n=k*p → n-1=(k-1)*q → a n=a (n-1)+1 → a n=a p*U → a (n-1)=a q*V →
      U=V+1 → r.Prime → a n=r^s → ((q-p).gcd (k-1))^D < p := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (SuperGrowth.superpolynomial (2*D))
  filter_upwards [eventually_gt_atTop (N^D),eventually_gt_atTop 22500]
    with p hpn hp₃ q k n U V r s hp hq hk hn hn' hu ha hb he hr has
  let d := (q-p).gcd (k-1)
  by_cases hd : d≤N
  · exact (Nat.pow_le_pow_left hd _).trans_lt hpn
  have ht := hN d (by omega)
  obtain ⟨hpq,_,_⟩ := aligned (by omega : 3≤p) hk hn hn'
  have hle := common_size hp hq (by omega) (by omega) hk hn hn' hu ha hb he hr has
  have hg := Nat.gcd_pos_of_pos_left (a (k-1)) (pos (q-p) (by omega))
  have h₁ : a d∣(a (q-p)).gcd (a (k-1)) :=
    Nat.dvd_gcd (term_dvd (Nat.gcd_dvd_left ..)) (term_dvd (Nat.gcd_dvd_right ..))
  by_contra! h
  have h₂ := Nat.pow_le_pow_left h 2
  rw [←pow_mul,mul_comm D 2] at h₂
  have h₃ := (h₂.trans_lt ht).trans_le (Nat.le_of_dvd hg h₁)
  have h₄ := (Nat.pow_lt_pow_left h₃ (by decide : 2≠0)).trans_le hle
  rw [←pow_mul,show 2*2=3+1 by decide,pow_succ'] at h₄
  exact hp₃.not_ge (Nat.lt_of_mul_lt_mul_right h₄).le

#print axioms small_gcd
end A211384Bridge.TwoPrimes
