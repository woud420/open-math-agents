import A211384Super
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.FieldTheory.Finite.Basic

/-!
# Prime factors of the halfway term in A211384

This file uses the standalone Lean and Mathlib v4.36.0 development in
A211384Super. A polynomial bound on the exponent suffices here. Lifting
bounds the total contribution of factors with prescribed orders, while
the halfway term grows faster than every polynomial.
-/

namespace A211384Escape
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Finset Filter SuperGrowth

def modulus (n : ℕ) := n.properDivisors.lcm a

theorem step_bound (n : ℕ) (hn : 3 ≤ n) : a n ≤ a (n-1) + modulus n := by
  unfold modulus
  rw [recurrence n hn, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

/-- For divisors d < e of n, the distinct quotients n/d and n/e differ by at least one. -/
private theorem divisor_gap {n d e : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (he : e ∣ n) (hlt : d < e) : d*d ≤ n*(e-d) := by
  obtain ⟨i, hi⟩ := hd
  obtain ⟨j, hj⟩ := he
  have hji : j < i := by
    by_contra! h
    have hi0 : 0 < i := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hi; omega)
    have hbad := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hi0) (Nat.mul_le_mul_left e h)
    omega
  have h := Nat.mul_le_mul_left (d*e) (Nat.succ_le_of_lt hji)
  have h1 : d*e*j = n*d := by rw [hj]; ring
  have h2 : d*e*i = n*e := by rw [hi]; ring
  rw [Nat.mul_succ, h1, h2] at h
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left d hlt.le
  omega

/-- Charge each squared divisor to the gap up to the next divisor. -/
private theorem packing {n : ℕ} (hn : 0 < n) (s : Finset ℕ) (e : ℕ) (he : e ∣ n)
    (hs : ∀ d ∈ s, d ∣ n ∧ d < e) :
    (∑ d ∈ s, d*d) ≤ n*(e-1) := by
  induction s using Finset.strongInductionOn generalizing e with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let m := s.max' h
      have hm : m ∈ s := s.max'_mem h
      obtain ⟨hmn,hme⟩ := hs m hm
      have hpos := Nat.pos_of_dvd_of_pos hmn hn
      have hr := ih (s.erase m) (Finset.erase_ssubset hm) m hmn (by
        intro d hd
        obtain ⟨hne,hd⟩ := Finset.mem_erase.mp hd
        exact ⟨(hs d hd).1, lt_of_le_of_ne (s.le_max' d hd) hne⟩)
      rw [← Finset.sum_erase_add s (fun d => d*d) hm]
      have hg := divisor_gap hn hmn he hme
      have heq : e-1 = m-1 + (e-m) := by omega
      rw [heq, Nat.mul_add]
      exact Nat.add_le_add hr hg
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem proper_packing (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.properDivisors, d*d) ≤ n*(n-1) :=
  packing hn _ _ dvd_rfl (fun _ hd => Nat.mem_properDivisors.mp hd)

private theorem pos (n : ℕ) (hn : 0 < n) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases ht : 3 ≤ n
    · rw [recurrence n ht]
      apply Nat.mul_pos (Nat.succ_pos _)
      apply Nat.pos_of_ne_zero
      apply Finset.lcm_ne_zero_iff.mpr
      intro d hd
      exact (ih d (Nat.mem_properDivisors.mp hd).2 (Nat.pos_of_mem_properDivisors hd)).ne'
    · obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
      all_goals decide

theorem quadratic_bound (n : ℕ) : a n ≤ 2^(n*(n-1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 3 ≤ n
    · let s := n.properDivisors
      have hm : modulus n ≤ ∏ d ∈ s, a d := by
        apply Nat.le_of_dvd
        · exact Finset.prod_pos (fun d hd => pos _ (Nat.pos_of_mem_properDivisors hd))
        · exact Finset.lcm_dvd (fun d hd => Finset.dvd_prod_of_mem _ hd)
      have hp : (∏ d ∈ s, a d) ≤ 2^(∑ d ∈ s, d*(d-1)) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_le_prod (fun d hd =>
          ih d (Nat.mem_properDivisors.mp hd).2)
      have he : (∑ d ∈ s, d*(d-1)) + 1 ≤ n*(n-1) := by
        have h1 : 1 ∈ s := Nat.mem_properDivisors.mpr ⟨one_dvd _, by omega⟩
        have hle : (∑ d ∈ s.erase 1, d*(d-1)) ≤ ∑ d ∈ s.erase 1, d*d :=
          Finset.sum_le_sum (fun d _ => Nat.mul_le_mul_left _ (Nat.sub_le ..))
        have hpack : (∑ d ∈ s, d*d) ≤ n*(n-1) := proper_packing n (by omega)
        rw [← Finset.sum_erase_add s (fun d => d*d) h1] at hpack
        rw [← Finset.sum_erase_add s (fun d => d*(d-1)) h1]
        omega
      have prev := ih (n-1) (by omega)
      have hprev : (n-1)*(n-1-1)+1 ≤ n*(n-1) := by
        have := Nat.mul_le_mul_left (n-1) (Nat.sub_le (n-1) 1)
        have heq : n*(n-1) = (n-1)*(n-1)+(n-1) := by
          rw [← Nat.succ_mul, show (n-1).succ = n by omega]
        omega
      have ha := Nat.pow_le_pow_right (by decide : 0 < 2) hprev
      have hb := Nat.pow_le_pow_right (by decide : 0 < 2) he
      rw [pow_succ] at ha hb
      have hstep := step_bound n hn
      omega
    · interval_cases n <;> decide

/-- When the prime support of x already occurs at t, passing from t to
t*k can increase each multiplicity only by the corresponding one in k. -/
theorem lift_divisor {x t k : ℕ} (ht : 0 < t) (hk : 0 < k)
    (hx : x ∣ 4^(t*k)-1) (hs : ∀ q : ℕ, q.Prime → q ∣ x → q ∣ 4^t-1) :
    x ∣ (4^t-1)*k := by
  have ht1 : 1 < (4:ℕ)^t := one_lt_pow₀ (by decide) ht.ne'
  have hk1 : 1 < (4:ℕ)^(t*k) := one_lt_pow₀ (by decide) (Nat.mul_pos ht hk).ne'
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q i hq hi
  by_cases h0 : i = 0
  · simp [h0]
  have hq' : q ∣ x := (dvd_pow_self q h0).trans hi
  have hd := hs q hq hq'
  have hn : ¬ q ∣ 4^t := by
    intro h
    have h1 := Nat.dvd_sub h hd
    rw [show 4^t - (4^t-1) = 1 by omega] at h1
    exact hq.not_dvd_one h1
  have ho : Odd q := hq.odd_of_ne_two (by
    rintro rfl
    exact hn ((show 2 ∣ 4 by decide).trans (dvd_pow_self 4 ht.ne')))
  have : Fact q.Prime := ⟨hq⟩
  have hv := Nat.multiplicity_pow_sub_pow ho ht1 hd hn hk.ne'
  rw [one_pow, ← pow_mul] at hv
  have hqk := (multiplicity_dvd_iff_le (by omega : (4:ℕ)^(t*k)-1 ≠ 0)).mp
    (hi.trans hx)
  rw [hv] at hqk
  apply (hq.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by omega) hk.ne')).mpr
  simpa only [Nat.factorization_mul (by omega : (4:ℕ)^t-1 ≠ 0) hk.ne',
    Finsupp.add_apply, Nat.factorization_def _ hq] using hqk

theorem power_bound {p j : ℕ} (he : a p = 4^j) : j ≤ p^2 := by
  have h := quadratic_bound p
  rw [he,show (4:ℕ) = 2^2 by decide, ← pow_mul] at h
  have hs := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h
  exact le_trans (by omega : j ≤ p*(p-1)) (by rw [sq]; exact Nat.mul_le_mul_left _ (by omega))

theorem captured {x j t : ℕ} (ht : 0 < t) (hj : 0 < j) (hx : x ∣ 4^j-1)
    (hs : ∀ q : ℕ, q.Prime → q ∣ x → q ∣ 4^t-1) : x ≤ 4^t*j := by
  have h := lift_divisor ht hj (hx.trans (Nat.pow_sub_one_dvd_pow_sub_one 4
    (dvd_mul_left j t))) hs
  have ht' : 1 < (4:ℕ)^t := one_lt_pow₀ (by decide) ht.ne'
  exact (Nat.le_of_dvd (Nat.mul_pos (by omega) hj) h).trans (Nat.mul_le_mul_right _ (by omega))

/-- When the same support is covered by several smaller periods, charge
each prime to just one of them. Only one copy of j is needed. -/
theorem captured_set {x j : ℕ} (T : Finset ℕ) (hj : 0 < j) (hx : x ∣ 4^j-1)
    (hs : ∀ q : ℕ, q.Prime → q ∣ x → ∃ t ∈ T, 0 < t ∧ q ∣ 4^t-1) :
    x ∣ (∏ t ∈ T, (4^t-1))*j := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q k hq hk
  by_cases hk0 : k = 0
  · simp [hk0]
  obtain ⟨t,ht,ht0,hqt⟩ := hs q hq ((dvd_pow_self q hk0).trans hk)
  have hl : q^k ∣ (4^t-1)*j := by
    apply lift_divisor ht0 hj ((hk.trans hx).trans
      (Nat.pow_sub_one_dvd_pow_sub_one 4 (dvd_mul_left j t)))
    intro r hr h
    rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)]
    exact hqt
  exact hl.trans (mul_dvd_mul (dvd_prod_of_mem (fun i => 4^i-1) ht) dvd_rfl)

theorem captured_bound {x j : ℕ} (T : Finset ℕ) (hj : 0 < j) (hx : x ∣ 4^j-1)
    (hs : ∀ q : ℕ, q.Prime → q ∣ x → ∃ t ∈ T, 0 < t ∧ q ∣ 4^t-1) :
    x ≤ 4^(∑ t ∈ T, t)*j := by
  let U := T.erase 0
  have hd := captured_set U hj hx (by
    intro q hq h
    obtain ⟨t,ht,ht0,hd⟩ := hs q hq h
    exact ⟨t,mem_erase.mpr ⟨ht0.ne',ht⟩,ht0,hd⟩)
  have hpos : 0 < ∏ t ∈ U, (4^t-1 : ℕ) := by
    apply prod_pos
    intro t ht
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (mem_erase.mp ht).1)
  refine (Nat.le_of_dvd (Nat.mul_pos hpos hj) hd).trans ?_
  apply Nat.mul_le_mul_right
  have hsum : ∑ t ∈ U, t ≤ ∑ t ∈ T, t := sum_le_sum_of_subset (erase_subset ..)
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 4) hsum)
  rw [← prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun _ _ => Nat.sub_le ..)

/-- A family of periods of total size at most a constant times log p
cannot cover all prime factors in the halfway term for large p. -/
theorem uncovered (C : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, a p = 4^j →
      ∀ T : Finset ℕ, (∑ t ∈ T, t) ≤ C * Nat.log 4 p →
        ∃ q : ℕ, q.Prime ∧ q ∣ a (p/2) ∧
          ∀ t ∈ T, 0 < t → ¬ q ∣ 4^t-1 := by
  have hhalf : Tendsto (fun p : ℕ => p/2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2*b)] with p hp
    omega
  filter_upwards [hhalf.eventually (superpolynomial (2*(C+2))),
    eventually_ge_atTop 8] with p hp hp8 hpr j he T hT
  have hu := OMA.A211384.prime_increment p (by omega) hpr
  have hj : 0 < j := by
    have ha := pos (p-1) (by omega)
    by_contra! h
    rw [show j=0 by omega, pow_zero] at he
    omega
  have hd : p/2 ∣ p-1 := by
    obtain ⟨k,hk⟩ := hpr.odd_of_ne_two (by omega)
    exact ⟨2,by omega⟩
  have hx : a (p/2) ∣ 4^j-1 := by rw [← he,hu,Nat.add_sub_cancel]; exact term_dvd hd
  by_contra! h
  have ha := captured_bound T hj hx (by
    intro q hq hq'
    obtain ⟨t,ht,ht0,hqt⟩ := h q hq hq'
    exact ⟨t,ht,ht0,hqt⟩)
  have hl : (4:ℕ)^(∑ t ∈ T, t) ≤ p^C := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 4) hT).trans
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 4 (by omega : p ≠ 0)) C
  have hq : p ≤ (p/2)^2 := by nlinarith [show 4 ≤ p/2 by omega,show p ≤ 2*(p/2)+1 by omega]
  apply hp.not_ge
  calc
    _ ≤ p^C*p^2 := ha.trans (Nat.mul_le_mul hl (power_bound he))
    _ = p^(C+2) := (pow_add ..).symm
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left hq _

/-- Whenever there is a fixed exponent saving in the comparison with
the square of the halfway term, both signs need prime factors outside
every family of periods of logarithmically bounded total size. -/
theorem both_signs (C r : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, a p = 4^j →
    (a p)^r * a (p/2) ≤ (a (p/2))^(2*r) →
    ∀ T : Finset ℕ, (∑ t ∈ T, t) ≤ C * Nat.log 4 p →
    ∀ u v : ℕ, u*v = a (p/2) → v ≤ 2^j+1 →
      ∃ q : ℕ, q.Prime ∧ q ∣ u ∧ ∀ t ∈ T, 0 < t → ¬ q ∣ 4^t-1 := by
  have hhalf : Tendsto (fun p : ℕ => p/2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2*b)] with p hp
    omega
  filter_upwards [hhalf.eventually (superpolynomial (2*((C+2+1)*(2*r)))),
    eventually_ge_atTop 8] with p hp hp8 hpr j he hsave T hT u v huv hv
  have hu := OMA.A211384.prime_increment p (by omega) hpr
  have hj : 0 < j := by
    have ha := pos (p-1) (by omega)
    by_contra! h
    rw [show j=0 by omega, pow_zero] at he
    omega
  have hd : p/2 ∣ p-1 := by
    obtain ⟨k,hk⟩ := hpr.odd_of_ne_two (by omega)
    exact ⟨2,by omega⟩
  have hx : a (p/2) ∣ 4^j-1 := by rw [← he,hu,Nat.add_sub_cancel]; exact term_dvd hd
  by_contra! h
  have ha := captured_bound T hj ((show u ∣ a (p/2) by rw [← huv]; exact dvd_mul_right ..).trans hx)
    (by
      intro q hq hq'
      obtain ⟨t,ht,ht0,hqt⟩ := h q hq hq'
      exact ⟨t,ht,ht0,hqt⟩)
  have hl : (4:ℕ)^(∑ t ∈ T, t) ≤ p^C := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 4) hT).trans
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 4 (by omega : p ≠ 0)) C
  have hq : p ≤ (p/2)^2 := by nlinarith [show 4 ≤ p/2 by omega,show p ≤ 2*(p/2)+1 by omega]
  have hu' : u ≤ p^(C+2) := by
    rw [pow_add]
    exact ha.trans (Nat.mul_le_mul hl (power_bound he))
  have hv' : v ≤ p*2^j := by
    have h1 : 1 ≤ (2:ℕ)^j := Nat.one_le_two_pow
    have := Nat.mul_le_mul_right (2^j) (show 2 ≤ p by omega)
    omega
  have hx' : a (p/2) ≤ p^(C+2+1)*2^j := by
    rw [pow_succ,mul_assoc,← huv]
    exact Nat.mul_le_mul hu' hv'
  have hs := hsave.trans (Nat.pow_le_pow_left hx' (2*r))
  have hrw : (2^j)^(2*r) = a p^r := by
    rw [pow_mul, ← pow_mul 2 j 2, Nat.mul_comm j, pow_mul 2 2 j, he]
    norm_num
  rw [mul_pow,hrw,Nat.mul_comm _ (a p^r)] at hs
  have hfinal := Nat.le_of_mul_le_mul_left hs (pow_pos (pos _ (by omega)) r)
  apply hp.not_ge
  refine hfinal.trans ?_
  rw [← pow_mul, pow_mul ((p:ℕ)/2) 2]
  exact Nat.pow_le_pow_left hq _


/-- At least one prime divisor has order growing faster than the square
root of the logarithm. This order divides both j and q-1. -/
theorem large_order (C : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, a p = 4^j →
      ∃ q : ℕ, q.Prime ∧ q ∣ a (p/2) ∧
        let t := orderOf (4 : ZMod q)
        t ∣ j ∧ t ∣ q-1 ∧ C * Nat.log 4 p < t^2 := by
  filter_upwards [uncovered C, eventually_ge_atTop 5] with p h hp hpr j he
  let B := Nat.sqrt (C * Nat.log 4 p)
  let T := Finset.range (B+1)
  have hT : (∑ t ∈ T, t) ≤ C * Nat.log 4 p := by
    have h1 : (∑ t ∈ T, t) ≤ B*B := by
      rw [show T = Finset.range (B+1) from rfl, Finset.sum_range_succ]
      have h2 : (∑ t ∈ Finset.range B, t) + B = ∑ t ∈ Finset.range B, (t+1) := by
        simp [Finset.sum_add_distrib]
      rw [h2]
      simpa using (Finset.sum_le_sum (s:=Finset.range B) (f:=fun i => i+1)
        (g:=fun _ => B) fun i hi => Finset.mem_range.mp hi)
    exact h1.trans (Nat.sqrt_le _)
  obtain ⟨q,hq,hd,hmiss⟩ := h hpr j he T hT
  have hu := OMA.A211384.prime_increment p (by omega) hpr
  have hj : 0 < j := by
    have ha := pos (p-1) (by omega)
    by_contra! h
    rw [show j=0 by omega, pow_zero] at he
    omega
  have hhalf : p/2 ∣ p-1 := by
    obtain ⟨k,hk⟩ := hpr.odd_of_ne_two (by omega)
    exact ⟨2,by omega⟩
  have hqj : q ∣ 4^j-1 := by rw [← he,hu,Nat.add_sub_cancel]; exact hd.trans (term_dvd hhalf)
  have : Fact q.Prime := ⟨hq⟩
  have iff_one (i : ℕ) : (4 : ZMod q)^i = 1 ↔ q ∣ 4^i-1 := by
    rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow i 4 (by decide)), ← ZMod.natCast_eq_natCast_iff]
    simp [eq_comm]
  have hj' := (iff_one j).mpr hqj
  have hn : (4:ZMod q) ≠ 0 := by
    intro hn
    rw [hn,zero_pow hj.ne'] at hj'
    exact zero_ne_one hj'
  have hdj := orderOf_dvd_iff_pow_eq_one.mpr hj'
  have hdq := ZMod.orderOf_dvd_card_sub_one hn
  refine ⟨q,hq,hd,hdj,hdq,?_⟩
  rw [sq,← Nat.sqrt_lt]
  by_contra! hle
  exact hmiss _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    (Nat.pos_of_dvd_of_pos hdj hj) ((iff_one _).mp (pow_orderOf_eq_one _))

end A211384Escape
