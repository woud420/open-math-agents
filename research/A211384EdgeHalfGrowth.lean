import A211384EdgeInitial
import A211384EdgeEighty
import A211384ProngTwice

/-!
# A lower bound at half the index whenever a doubling quotient is small
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {n r p q : ℕ}

theorem low_double (hn : 7 ≤ n) (hv : mult 2 n=2) : 2500000 < n := by
  by_contra! h
  have := initial_two hn h
  rw [mult_eq 2 n,hv] at this
  omega

theorem half_growth (hn : 400 ≤ n) (hu : n ≤ 2^129) :
    120*a ((n+1)/2) < a (2*n) ∨
      a n + 40*a ((n+1)/2) < a (2*n) := by
  let m := (n+1)/2
  change 120*a m < a (2*n) ∨ a n + 40*a m < a (2*n)
  have h₁ : n ≤ 2*m := by unfold m; omega
  have h₂ := increasing.monotone h₁
  have h₃ : 2*m-1 ≤ n := by unfold m; omega
  have h₄ := increasing.monotone (show 2*(2*m-1) ≤ 2*n by omega)
  by_cases h : m ≤ 2500000
  · have h₅ : 2*a n ≤ a (2*n) := by
      rw [mult_eq 2 n]
      exact Nat.mul_le_mul_right _ (mult_lower (by omega) 2)
    have h₆ := (initial_odd (show 200 ≤ m by unfold m;omega) h).trans_le
      (increasing.monotone h₃)
    exact .inr (by omega)
  have h₆ := covered_wide (show 2500000 ≤ m by omega)
    (by unfold m;norm_num at hu ⊢;omega)
  unfold Wide at h₆
  rcases lt_or_eq_of_le h₁ with h'|h'
  · have := increasing h'
    omega
  have := increasing (show 2*(2*m-1)<2*n by omega)
  omega

theorem drop_growth (hn : 7 ≤ n) (hu : n ≤ 2^129) (hv : mult 2 n=2) :
    40*a ((n+1)/2) < a n := by
  have hl := low_double hn hv
  have h := half_growth (by omega : 400 ≤ n) hu
  rw [mult_eq 2 n,hv] at h
  omega

theorem many_factors (hn : 8 ≤ n) (hu : n ≤ 2^129)
    (hv : mult 2 n=2) (hw : 2 < mult 2 (n-1)) (hp : p.Prime) (hq : q.Prime) :
    n ≠ p*q := by
  intro h
  have he := (A211384Prong.drop_two hn hv hw).2.2.2 p q hp hq h
  obtain ⟨r,hr⟩ := he
  have h₁ : r.Prime := by
    rw [h] at hr
    rcases Nat.prime_two.dvd_mul.mp (show 2∣p*q from ⟨r,hr⟩) with he|he
    · rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp he |>.symm] at hr
      rwa [←Nat.eq_of_mul_eq_mul_left (by decide : 0<2) hr]
    rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp he |>.symm,mul_comm p] at hr
    rwa [←Nat.eq_of_mul_eq_mul_left (by decide : 0<2) hr]
  have hl := low_double (by omega) hv
  have h₂ := drop_growth (by omega) hu hv
  rw [show (n+1)/2=r by omega,hr,mult_eq 2 r] at h₂
  rw [hr] at hv hw
  have h₃ := (A211384Prong.twice_prime h₁ (by omega) hv hw).1
  have := Nat.lt_of_mul_lt_mul_right h₂
  omega

end A211384Edge
#print axioms A211384Edge.low_double
#print axioms A211384Edge.half_growth
#print axioms A211384Edge.drop_growth
#print axioms A211384Edge.many_factors
