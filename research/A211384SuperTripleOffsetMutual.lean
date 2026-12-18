import A211384SuperTripleOffsetTwo

/-!
# Simultaneous large prime powers in both reduced directions
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

open PairWindow
theorem order_missing (ho : p≤q) (hp : 0<p) : missing n p q≤missing n q p := by
  unfold missing
  rw [Nat.gcd_comm (a (n/p))]
  exact Nat.div_le_div_right (increasing.monotone (Nat.div_le_div_left ho hp))

theorem missing_coprime (hn : 0<n) (hq : q.Prime) (hd : q∣n) :
    (missing n p q).Coprime (missing n q p) := by
  unfold missing
  rw [Nat.gcd_comm (a (n/p))]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _
    (apos (Nat.div_pos (Nat.le_of_dvd hn hd) hq.pos)))

theorem big_power (h : A.factorial<x) :
    ∃ r i : ℕ, r.Prime ∧ A<r^i ∧ r^i∣x := by
  by_contra! hh
  apply h.not_ge
  apply Nat.le_of_dvd (Nat.factorial_pos A)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro r i hr hi
  exact Nat.dvd_factorial (pow_pos hr.pos _) (le_of_not_gt fun e => hh r i hr e hi)

theorem mutual_powers (C A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 2≤t → Q t n<Q t (n-1) → Q t n≤C →
    let p := n.minFac
    ∃ q r s i j : ℕ, q.Prime ∧ q∣n ∧ p<q ∧ A<n/q ∧ n/q<n/p ∧
      r.Prime ∧ s.Prime ∧ r≠s ∧ A<r^i ∧ A<s^j ∧
      r^i∣missing n p q ∧ s^j∣missing n q p := by
  filter_upwards [contributes C (A+(A+1).factorial),eventually_gt_atTop 1] with n h hn t ht hw hv
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn.ne'
  have hd : p∣n := Nat.minFac_dvd n
  obtain ⟨q,hq,hq',hne,hu,hg,_⟩ := h t ht hw hv p hp.two_le hd
  have ho : p<q := lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le hq') hne
  have hl := hg.trans_le (order_missing ho.le hp.pos)
  obtain ⟨r,i,hr,hi,hri⟩ := big_power (show (A+1).factorial<missing n p q by omega)
  obtain ⟨s,j,hs,hj,hsj⟩ := big_power (show (A+1).factorial<missing n q p by omega)
  refine ⟨q,r,s,i,j,hq,hq',ho,by omega,(Nat.div_lt_div_left (by omega) hq' hd).mpr ho,
    hr,hs,?_,by omega,by omega,hri,hsj⟩
  rintro rfl
  have h₁ : i≠0 := by
    rintro rfl
    rw [pow_zero] at hi
    omega
  have h₂ : j≠0 := by rintro rfl;rw [pow_zero] at hj;omega
  have hc := missing_coprime (p:=p) (by omega) hq hq'
  have h₃ := Nat.dvd_gcd ((dvd_pow_self r h₁).trans hri) ((dvd_pow_self r h₂).trans hsj)
  rw [hc.gcd_eq_one] at h₃
  exact hr.ne_one (Nat.eq_one_of_dvd_one h₃)

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.order_missing
#print axioms SuperGrowth.Triple.Offset.missing_coprime
#print axioms SuperGrowth.Triple.Offset.mutual_powers
