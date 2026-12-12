import OMAReductions.R_oeis_a211384_R1_H1_R1
import Mathlib

/-!
# Necessary conditions for powers of four in OEIS A211384

The sequence and recurrence come from the Left to Solve repository at
399367a70921e6fe29da1977f4b5a033a50376c0 (statement by @luciusacarr).
The two private table lemmas are reproduced under Apache 2.0 from
reductions/oeis-a211384.R1.H1.R1.lean at that revision.

The main results are `candidate`, `square_constraints`, and `concrete_lower`.
The exclusion for unbounded p remains open.
-/

namespace A211384Research

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open Real

noncomputable def weight (n : ℕ) : ℝ := n * √(n : ℝ)
noncomputable def mass (p : ℕ) := (weight p)⁻¹

private theorem mass_nonneg (p : ℕ) : 0 ≤ mass p := by
  unfold mass weight
  positivity

private theorem small_mass (p : ℕ) (hp : 0 < p) (k : ℝ)
    (hk : 0 < k) (h : 1 ≤ k^2 * (p:ℝ)^3) : mass p ≤ k := by
  have hr : (0:ℝ) < p := by exact_mod_cast hp
  unfold mass weight
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  have h1 : (k * (p * √(p:ℝ)))^2 = k^2 * (p:ℝ)^3 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hr.le]
    ring
  have h2 : 0 ≤ k * (p * √(p:ℝ)) := by positivity
  nlinarith

private theorem small_primes (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p < 33) : ∑ p ∈ s, mass p ≤ 792/1000 := by
  have hsub : s ⊆ ({2,3,5,7,11,13,17,19,23,29,31} : Finset ℕ) := by
    intro p hp
    have h : ∀ q : Fin 33, q.val.Prime → q.val ∈ ({2,3,5,7,11,13,17,19,23,29,31} : Finset ℕ) := by
      decide
    exact h ⟨p, (hs p hp).2⟩ (hs p hp).1
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => mass_nonneg p)).trans
  norm_num [Finset.sum_insert]
  linarith [small_mass 2 (by decide) (354/1000) (by norm_num) (by norm_num),
    small_mass 3 (by decide) (193/1000) (by norm_num) (by norm_num),
    small_mass 5 (by decide) (90/1000) (by norm_num) (by norm_num),
    small_mass 7 (by decide) (54/1000) (by norm_num) (by norm_num),
    small_mass 11 (by decide) (28/1000) (by norm_num) (by norm_num),
    small_mass 13 (by decide) (22/1000) (by norm_num) (by norm_num),
    small_mass 17 (by decide) (15/1000) (by norm_num) (by norm_num),
    small_mass 19 (by decide) (13/1000) (by norm_num) (by norm_num),
    small_mass 23 (by decide) (10/1000) (by norm_num) (by norm_num),
    small_mass 29 (by decide) (7/1000) (by norm_num) (by norm_num),
    small_mass 31 (by decide) (6/1000) (by norm_num) (by norm_num)]

private theorem gap {p : ℕ} (hp : 25 ≤ p) :
    mass p + 1 / √(p:ℝ) ≤ 1 / √((p:ℝ)-2) := by
  have hp' : (25:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0:ℝ) < p := by linarith
  have h2 : 0 < (p:ℝ) - 2 := by linarith
  have h : ((p:ℝ)+1)*√((p:ℝ)-2) ≤ (p:ℝ)*√(p:ℝ) := by
    have hsq : (((p:ℝ)+1)*√((p:ℝ)-2))^2 ≤ ((p:ℝ)*√(p:ℝ))^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hpos.le, Real.sq_sqrt h2.le]
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  unfold mass weight
  rw [← one_div]
  field_simp
  linarith

private theorem tail (s : Finset ℕ) (b : ℕ) (hb : 23 ≤ b)
    (hs : ∀ p ∈ s, b+2 ≤ p ∧ p % 2 = 1) :
    ∑ p ∈ s, mass p ≤ 1 / √(b:ℝ) := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · let p := s.min' hn
      have hp : p ∈ s := s.min'_mem hn
      obtain ⟨hbp,hodd⟩ := hs p hp
      have hr := ih (s.erase p) (Finset.erase_ssubset hp) p (by omega) (by
        intro q hq
        obtain ⟨hne,hqs⟩ := Finset.mem_erase.mp hq
        have hle : p ≤ q := s.min'_le _ hqs
        have := (hs q hqs).2
        omega)
      rw [← Finset.add_sum_erase s mass hp]
      apply ((add_le_add_right hr _).trans (gap (p := p) (by omega))).trans
      have hh : (b:ℝ) + 2 ≤ p := by exact_mod_cast hbp
      have hb' : (23:ℝ) ≤ b := by exact_mod_cast hb
      exact one_div_le_one_div_of_le (Real.sqrt_pos_of_pos (by linarith))
        (Real.sqrt_le_sqrt (by linarith))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty]
      positivity

private theorem divisor_budget (n : ℕ) (hn : 8 ≤ n) :
    (∑ p ∈ n.primeFactors, mass p) * weight n + 4 ≤ weight n := by
  have hpos : 0 ≤ weight n := by unfold weight; positivity
  have hsmall := small_primes (n.primeFactors.filter (fun p => p < 33)) (by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors h₁, h₂⟩)
  by_cases h : n < 33
  · have heq : n.primeFactors.filter (fun p => p < 33) = n.primeFactors := by
      apply Finset.filter_true_of_mem
      intro p hp
      exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) h
    rw [heq] at hsmall
    have h8 : (8:ℝ) ≤ n := by exact_mod_cast hn
    have hroot : (5:ℝ)/2 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    have hw : 20 ≤ weight n := by unfold weight; nlinarith
    linarith [mul_le_mul_of_nonneg_right hsmall hpos]
  · have h33 : (33:ℝ) ≤ n := by exact_mod_cast (le_of_not_gt h)
    have hroot : 11/2 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    have hw : 180 ≤ weight n := by unfold weight; nlinarith
    have ht := tail (n.primeFactors.filter (fun p => ¬ p < 33)) 31 (by decide) (by
      intro p hp
      obtain ⟨hm,hnlt⟩ := Finset.mem_filter.mp hp
      have := (Nat.prime_of_mem_primeFactors hm).eq_two_or_odd
      omega)
    have hnum : 1 / √((31:ℕ):ℝ) ≤ 18/100 := by
      rw [div_le_iff₀ (by positivity)]
      have h31 : 100/18 ≤ √((31:ℕ):ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    have hsum : (∑ p ∈ n.primeFactors, mass p) ≤ 972/1000 := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p < 33)]
      linarith
    linarith [mul_le_mul_of_nonneg_right hsum hpos]

theorem packing (n : ℕ) (hn : 8 ≤ n) :
    (∑ p ∈ n.primeFactors, weight (n/p)) + 4 ≤ weight n := by
  have heq : (∑ p ∈ n.primeFactors, weight (n/p)) =
      (∑ p ∈ n.primeFactors, mass p) * weight n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hpp := (Nat.prime_of_mem_primeFactors hp).pos
    have hprod : weight n = weight p * weight (n / p) := by
      conv_lhs => rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)]
      unfold weight
      rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
      ring
    have hpos : 0 < weight p := by unfold weight; positivity
    rw [hprod, mass, inv_mul_cancel_left₀ hpos.ne']
  rw [heq]
  exact divisor_budget n hn

theorem positive (n : ℕ) (hn : 0 < n) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ht : 3 ≤ n
    · rw [recurrence n ht]
      apply Nat.mul_pos (Nat.succ_pos _)
      apply Nat.pos_of_ne_zero
      apply Finset.lcm_ne_zero_iff.mpr
      intro d hd
      exact (ih d (Nat.mem_properDivisors.mp hd).2 (Nat.pos_of_mem_properDivisors hd)).ne'
    · obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
      all_goals decide

theorem step (n : ℕ) (hn : 3 ≤ n) :
    a n ≤ a (n-1) + ∏ p ∈ n.primeFactors, a (n/p) := by
  have hp : 0 < ∏ p ∈ n.primeFactors, a (n/p) := by
    apply Finset.prod_pos
    intro p hp
    have hm := Nat.dvd_of_mem_primeFactors hp
    exact positive _ (Nat.div_pos (Nat.le_of_dvd (by omega) hm)
      (Nat.prime_of_mem_primeFactors hp).pos)
  have hm : n.properDivisors.lcm a ∣ ∏ p ∈ n.primeFactors, a (n/p) := by
    apply Finset.lcm_dvd
    intro d hd
    obtain ⟨⟨c, hc⟩,hlt⟩ := Nat.mem_properDivisors.mp hd
    have hc1 : c ≠ 1 := by rintro rfl; simp_all
    obtain ⟨p, hpr, t, ht⟩ := Nat.exists_prime_and_dvd hc1
    have heq : n = (d*t)*p := by rw [hc, ht]; ac_rfl
    have hpm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hpr,heq ▸ dvd_mul_left _ _,by omega⟩
    apply dvd_trans (term_dvd (d := d) (n := n/p) ?_)
      (Finset.dvd_prod_of_mem (fun p => a (n/p)) hpm)
    rw [heq, Nat.mul_div_cancel _ hpr.pos]
    exact dvd_mul_right _ _
  rw [recurrence n hn, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.le_of_dvd hp hm)

noncomputable def budget (n : ℕ) := ⌊weight n / 2⌋₊ + if n = 2 then 1 else 0

private theorem budget_cast (n : ℕ) :
    (budget n : ℝ) ≤ weight n / 2 + if n = 2 then 1 else 0 := by
  unfold budget
  push_cast
  have hw : 0 ≤ weight n / 2 := by unfold weight; positivity
  exact add_le_add_left (Nat.floor_le hw) _

private theorem prev (n : ℕ) (hn : 8 ≤ n) : budget (n-1)+1 ≤ budget n := by
  have hm : (2:ℝ) ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by
    have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have hh : ((n-1:ℕ):ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hw : weight (n-1) + 2 ≤ weight n := by
    unfold weight
    have hle : √((n-1 : ℕ):ℝ) ≤ √(n:ℝ) := Real.sqrt_le_sqrt (by rw [hh]; linarith)
    have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) (n-1))
    rw [hh] at hmul ⊢
    linarith
  simp only [budget, if_neg (show n-1 ≠ 2 by omega), if_neg (show n ≠ 2 by omega), add_zero]
  rw [← Nat.floor_add_one (by unfold weight; positivity)]
  exact Nat.floor_mono (by linarith)

private theorem parts (n : ℕ) (hn : 8 ≤ n) :
    (∑ p ∈ n.primeFactors, budget (n/p)) + 1 ≤ budget n := by
  have hb : (∑ p ∈ n.primeFactors, if n/p = 2 then (1:ℝ) else 0) ≤ 1 := by
    have hd : ∀ p ∈ n.primeFactors, n/p = 2 → p = n/2 := by
      intro p hp h
      have := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
      rw [h] at this
      omega
    apply le_trans (b := ∑ p ∈ n.primeFactors, if n/2 = p then (1:ℝ) else 0)
    · refine Finset.sum_le_sum (fun p hp => ?_)
      by_cases h : n/p = 2
      · simp [h, (hd p hp h).symm]
      · simp [h]; split <;> norm_num
    · rw [Finset.sum_ite_eq]; split <;> norm_num
  have hs := Finset.sum_le_sum (s := n.primeFactors) (fun p _ => budget_cast (n/p))
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at hs
  unfold budget
  rw [if_neg (show n ≠ 2 by omega), add_zero]
  apply Nat.le_floor
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  unfold budget at hs
  linarith [packing n hn]

private theorem initial (n : ℕ) (hn : n < 8) : a n ≤ 2 ^ budget n := by
  have h : ∃ e : ℕ, a n ≤ 2^(e + if n = 2 then 1 else 0) ∧ (2*e)^2 ≤ n^3 := by
    interval_cases n
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
  obtain ⟨e,ha,he⟩ := h
  apply ha.trans
  apply Nat.pow_le_pow_right (by decide)
  unfold budget
  apply Nat.add_le_add_right
  apply Nat.le_floor
  have ht : ((2:ℝ)*e)^2 ≤ (n:ℝ)^3 := by exact_mod_cast he
  have heq : weight n ^ 2 = (n:ℝ)^3 := by
    unfold weight
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hw : 0 ≤ weight n := by unfold weight; positivity
  nlinarith

/-- Only maximal proper divisors contribute to the lcm. Their weights sum to
strictly less than the weight of the whole index, with room for rounding. -/
theorem growth (n : ℕ) : a n ≤ 2 ^ budget n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 8
    · exact initial n hn
    have hn' := le_of_not_gt hn
    have h1 := (ih (n-1) (by omega)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show budget (n-1) ≤ budget n - 1 from by
        have := prev n hn'
        omega))
    have h2 : (∏ p ∈ n.primeFactors, a (n/p)) ≤ 2 ^ (budget n - 1) := by
      have hprod : (∏ p ∈ n.primeFactors, a (n/p)) ≤
          ∏ p ∈ n.primeFactors, 2 ^ budget (n/p) :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun p hp => ih _ (Nat.div_lt_self (by omega) (Nat.prime_of_mem_primeFactors hp).one_lt))
      rw [Finset.prod_pow_eq_pow_sum] at hprod
      exact hprod.trans (Nat.pow_le_pow_right (by decide) (by have := parts n hn'; omega))
    have hb : budget n - 1 + 1 = budget n := by have := prev n hn'; omega
    have hsum := Nat.add_le_add h1 h2
    rw [← Nat.mul_two, ← pow_succ, hb] at hsum
    exact (step n (by omega)).trans hsum

/-- An entirely integral exponent bound, independent of the preceding terms. -/
theorem exponent_bound {n j : ℕ} (hn : 3 ≤ n) (h : a n = 4^j) :
    16 * j^2 ≤ n^3 := by
  have hb := growth n
  rw [h,show (4:ℕ)=2^2 by decide,← pow_mul] at hb
  have hl := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb
  have hr := budget_cast n
  rw [if_neg (show n ≠ 2 by omega)] at hr
  have he : (4:ℝ)*j ≤ weight n := by
    have ht : (2:ℝ) * j ≤ budget n := by exact_mod_cast hl
    linarith
  have hs := pow_le_pow_left₀ (by positivity) he 2
  unfold weight at hs
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hs
  have : (16:ℝ) * (j:ℝ)^2 ≤ (n:ℝ)^3 := by linarith
  exact_mod_cast this

def modulus (n : ℕ) := n.properDivisors.lcm a

theorem step_bound (n : ℕ) (hn : 3 ≤ n) : a n ≤ a (n-1) + modulus n := by
  unfold modulus
  rw [recurrence n hn, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

/-- Upper envelope starting at a known earlier term. -/
def envelope (b t : ℕ) := a b + ∑ i ∈ Finset.range t, modulus (b+i+1)

theorem envelope_bound (b t : ℕ) (hb : 2 ≤ b) : a (b+t) ≤ envelope b t := by
  induction t with
  | zero => simp [envelope]
  | succ t ih =>
    have h := step_bound (b+t+1) (by omega)
    rw [Nat.add_sub_cancel] at h
    unfold envelope at *
    rw [Finset.sum_range_succ, ← Nat.add_assoc, ← Nat.add_assoc (a b)]
    exact h.trans (Nat.add_le_add_right ih _)

/-- The moduli in this bound use only terms at indices at most b. -/
theorem earlier_indices {b t i d : ℕ} (ht : t ≤ b) (hi : i < t)
    (hd : d ∈ (b+i+1).properDivisors) : d ≤ b := by
  obtain ⟨⟨k,hk⟩,hlt⟩ := Nat.mem_properDivisors.mp hd
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  have := Nat.mul_le_mul_left d hk2
  omega

theorem exponent_window {p b j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hb : p = 2*b+1)
    (hj : a p = 4^j) :
    a b < 4^j ∧ j ≤ Nat.log 4 (envelope b b + 1) ∧ 16*j^2 ≤ p^3 := by
  have hpa := OMA.A211384.prime_increment p (by omega) hp
  have hbound := envelope_bound b b (by omega)
  rw [show b+b = p-1 by omega] at hbound
  have hd : a b ∣ a (p-1) := term_dvd ⟨2,by omega⟩
  have hh := Nat.le_of_dvd (positive (p-1) (by omega)) hd
  refine ⟨by omega, Nat.le_log_of_pow_le (by decide) (by omega), ?_⟩
  exact exponent_bound (by omega) hj

theorem order_constraint {p d j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : d ∣ p-1) (hj : a p = 4^j) :
    orderOf (4 : ZMod (a d)) ∣ j := by
  have hu := OMA.A211384.prime_increment p hp3 hp
  have hdiv : a d ∣ 4^j-1 := by
    rw [← hj, hu, Nat.add_sub_cancel]
    exact term_dvd hd
  have he : 1 ≡ 4^j [MOD a d] := (Nat.modEq_iff_dvd' (by omega)).mpr hdiv
  apply orderOf_dvd_iff_pow_eq_one.mpr
  simpa using ((ZMod.natCast_eq_natCast_iff 1 (4^j) (a d)).mpr he).symm

/-- Exclude a power of four using just the terms up to the halfway point. -/
theorem exclude_by_order {p b d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hb : p = 2*b+1)
    (hd : d ∣ p-1) (hlarge : Nat.log 4 (envelope b b + 1) < orderOf (4 : ZMod (a d))) :
    ∀ j : ℕ, a p ≠ 4^j := by
  intro j hj
  obtain ⟨h1,h2,_⟩ := exponent_window hp hp5 hb hj
  have hj0 : 0 < j := by
    by_contra! hz
    have hpos := positive b (by omega)
    rw [show j = 0 by omega, pow_zero] at h1
    omega
  have := Nat.le_of_dvd hj0 (order_constraint hp (by omega) hd hj)
  omega

/-- A finite search in a window whose endpoints and modulus use the first b terms. -/
def passes (b : ℕ) (j : ℕ) : Prop :=
  a b < 4^j ∧ 4^j ≤ envelope b b + 1 ∧ a b ∣ 4^j-1

theorem passes_of_power {p b j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hb : p = 2*b+1) (hj : a p = 4^j) : passes b j := by
  have hbound := envelope_bound b b (by omega)
  rw [show b+b = p-1 by omega] at hbound
  have hu := OMA.A211384.prime_increment p (by omega) hp
  refine ⟨(exponent_window hp hp5 hb hj).1, by omega, ?_⟩
  rw [← hj, hu, Nat.add_sub_cancel]
  exact term_dvd ⟨2, by omega⟩

/-- The interval contains at most one possible exponent when the earlier term is large.
Two successful exponents would force their quotient to be at least a b + 1. -/
theorem passes_unique {b i j : ℕ} (hi : passes b i) (hj : passes b j)
    (hsmall : envelope b b + 1 < (a b + 1)^2) : i = j := by
  suffices ∀ r t, passes b r → passes b t → r < t → False by
    rcases lt_trichotomy i j with h|h|h
    · exact (this i j hi hj h).elim
    · exact h
    · exact (this j i hj hi h).elim
  intro r t hr ht hrt
  obtain ⟨hl,_,hd⟩ := hr
  obtain ⟨_,hu,he⟩ := ht
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hrt.le
  have hk0 : 0 < k := by omega
  have hv : 1 < (4:ℕ)^k := one_lt_pow₀ (by decide) hk0.ne'
  have hprod : 4^t = 4^r * 4^k := by rw [hk, pow_add]
  have hh : a b ∣ 4^k - 1 := by
    have hsub := Nat.dvd_sub he (dvd_mul_of_dvd_left hd (4^k))
    rw [hprod, Nat.sub_mul, Nat.one_mul] at hsub
    have haux : (4:ℕ)^k ≤ 4^r*4^k := Nat.le_mul_of_pos_left _ (by positivity)
    rwa [show 4^r * 4^k - 1 - (4^r * 4^k - 4^k) = 4^k - 1 by omega] at hsub
  have hlk := Nat.le_of_dvd (by omega : 0 < 4^k - 1) hh
  have hx := Nat.mul_le_mul (show a b + 1 ≤ 4^r from hl) (show a b + 1 ≤ 4^k by omega)
  rw [sq] at hsmall
  exact hsmall.not_ge (hx.trans (hprod ▸ hu))

set_option maxRecDepth 48000 in
set_option maxHeartbeats 1800000 in
theorem exceptional_71 : a 71 = 6826 := by decide +kernel

theorem not_power_71 (j : ℕ) : a 71 ≠ 4^j := by
  rw [exceptional_71]
  rcases le_or_gt j 6 with h | h
  · have := Nat.pow_le_pow_right (by decide : 0 < 4) h
    omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 4) (show 7 ≤ j by omega)
    omega

private theorem split_coprime {j : ℕ} (hj : 0 < j) :
    Nat.Coprime (2^j-1) (2^j+1) := by
  have hd : 2 ∣ 2^j := dvd_pow_self 2 hj.ne'
  have hpos : 0 < (2:ℕ)^j := by positivity
  apply Nat.coprime_of_dvd'
  intro r hr h₁ h₂
  have htwo : r ∣ 2 := by
    have := Nat.dvd_sub h₂ h₁
    rwa [show 2^j+1-(2^j-1) = 2 by omega] at this
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp htwo
  omega

private theorem split_product (j : ℕ) : (4:ℕ)^j-1 = (2^j-1)*(2^j+1) := by
  rw [show (4:ℕ) = 2*2 by decide, mul_pow, Nat.sub_mul, Nat.mul_add,
    Nat.mul_one, Nat.one_mul]
  omega

/-- The halfway term splits between two coprime factors. -/
theorem split_half {b j : ℕ} (h : passes b j) (hb : 0 < b) :
    ∃ u v : ℕ, u * v = a b ∧ u.Coprime v ∧ u ∣ 2^j-1 ∧ v ∣ 2^j+1 ∧
      u ≤ 2^j-1 ∧ v ≤ 2^j+1 := by
  obtain ⟨hl,_,hd⟩ := h
  have hj : 0 < j := by
    by_contra! ht
    have := positive b hb
    rw [show j = 0 by omega, pow_zero] at hl
    omega
  rw [split_product] at hd
  obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp hd
  have hbig := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hj.ne'
  exact ⟨u,v,he,((split_coprime hj).of_dvd_left hu).of_dvd_right hv,hu,hv,
    Nat.le_of_dvd (by omega) hu,Nat.le_of_dvd (by omega) hv⟩

/-- Every prime power in any earlier divisor term has to fit on one side of the split. -/
theorem prime_power_limit {p b d j m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hb : p = 2*b+1) (hd : d ∣ p-1) (hj : a p = 4^j)
    (hm : IsPrimePow m) (hmd : m ∣ a d) :
    (m-1)^2 ≤ envelope b b + 1 := by
  obtain ⟨hl,hu,_⟩ := passes_of_power hp hp5 hb hj
  have hjp : 0 < j := by
    by_contra! ht
    have := positive b (by omega)
    rw [show j = 0 by omega, pow_zero] at hl
    omega
  have hf : m ∣ (2^j-1)*(2^j+1) := by
    rw [← split_product, ← hj, OMA.A211384.prime_increment p (by omega) hp, Nat.add_sub_cancel]
    exact hmd.trans (term_dvd hd)
  have hsmall : m ≤ 2^j+1 := by
    obtain ⟨r,k,hr,_,rfl⟩ := (isPrimePow_nat_iff _).mp hm
    rcases Nat.coprime_or_dvd_of_prime hr (2^j-1) with hc | hr1
    · exact Nat.le_of_dvd (Nat.succ_pos _) ((hc.pow_left k).dvd_of_dvd_mul_left hf)
    · have hc := (split_coprime hjp).of_dvd_left hr1
      have hbig := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hjp.ne'
      exact (Nat.le_of_dvd (by omega) ((hc.pow_left k).dvd_of_dvd_mul_right hf)).trans
        (by omega)
  have hpos := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hjp.ne'
  have ht := Nat.pow_le_pow_left (show m - 1 ≤ 2^j by omega) 2
  rw [← pow_mul, Nat.mul_comm j, pow_mul] at ht
  exact ht.trans hu

private theorem gap_form {t s x : ℕ} (ht : 1 < t)
    (hdiv : 2^t - 1 ∣ x) (hl : x < 2^s) (hu : 2^s ≤ x + 2^t) :
    ∃ r, 1 ≤ r ∧ r ≤ t ∧ t ∣ s-r ∧ x + 2^r = 2^s ∨ r = 0 ∧ x+1 = 2^s := by
  let k := s%t
  have hk : k < t := Nat.mod_lt _ (by omega)
  have ht2 : 2 ≤ 2^t := Nat.one_lt_two_pow (by omega)
  have ht3 : 2^k < 2^t := Nat.pow_lt_pow_right (by decide) hk
  have ht4 : 1 ≤ 2^k := Nat.one_le_two_pow
  have hd : 2^t - 1 ∣ 2^s - 2^k := by
    have h := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right t (s/t))
    have hpow : 2^s = 2^(t*(s/t)) * 2^k := by rw [← pow_add, Nat.div_add_mod]
    rw [hpow]
    simpa [Nat.sub_mul] using dvd_mul_of_dvd_left h (2^k)
  have ht5 : 2^k ≤ 2^s := Nat.pow_le_pow_right (by decide) (Nat.mod_le ..)
  have he : 2^s-x ≡ 2^k [MOD 2^t-1] := by
    have he' := (Nat.modEq_iff_dvd' ht5).mpr hd
    have he'' := (Nat.modEq_iff_dvd' (show 2^s-x ≤ 2^s by omega)).mpr
        (by rwa [show 2^s-(2^s-x)=x by omega] : 2^t-1 ∣ 2^s-(2^s-x))
    exact he''.trans he'.symm
  have hdif : 2^s-x = 2^k ∨ (2^s-x = 2^t ∧ k = 0) := by
    rcases le_total (2^s-x) (2^k) with h|h
    · by_cases hs : 2^s-x = 2^k
      · exact Or.inl hs
      have := Nat.le_of_dvd (show 0 < 2^k - (2^s-x) by omega) ((Nat.modEq_iff_dvd' h).mp he)
      omega
    · by_cases hs : 2^s-x = 2^k
      · exact Or.inl hs
      have := Nat.le_of_dvd (show 0 < 2^s-x-2^k by omega) ((Nat.modEq_iff_dvd' h).mp he.symm)
      have hk0 : k = 0 := by
        by_contra hk'
        have := Nat.one_lt_two_pow hk'
        omega
      exact Or.inr ⟨by omega,hk0⟩
  have hte : t*(s/t)+k = s := Nat.div_add_mod ..
  rcases hdif with h|⟨h,hk0⟩
  · by_cases hk' : k = 0
    · rw [hk',pow_zero] at h
      exact ⟨0,Or.inr ⟨rfl,by omega⟩⟩
    · exact ⟨k,Or.inl ⟨by omega,hk.le,⟨s/t,by omega⟩,by omega⟩⟩
  · have hts : t ∣ s := ⟨s/t,by omega⟩
    exact ⟨t,Or.inl ⟨by omega,le_rfl,Nat.dvd_sub hts dvd_rfl,by omega⟩⟩

/-- At a square of the prime index, the greedy increment is a power of two.
The exponent left after removing this power is a multiple of the prime-index exponent. -/
theorem square_shape {p t s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ht : 1 < t) (h : a p = 2^t) (hs : a (p^2) = 2^s) :
    ∃ r, 1 ≤ r ∧ r ≤ t ∧ t ∣ s-r ∧ a (p^2-1) + 2^r = 2^s := by
  have hn : 3 ≤ p^2 := by nlinarith
  have he : (p^2).properDivisors.lcm a = 2^t := (prime_power_lcm (k:=1) hp).trans (by simpa using h)
  have hrec := recurrence (p^2) hn
  rw [hs,he, Nat.add_mul, one_mul] at hrec
  have h₁ := Nat.lt_div_mul_add (a:=a (p^2-1)) (by positivity : 0 < 2^t)
  have h₂ := Nat.div_mul_le_self (a (p^2-1)) (2^t)
  have h₃ : 2^t-1 ∣ a (p^2-1) := by
    rw [← h, OMA.A211384.prime_increment p (by omega) hp,Nat.add_sub_cancel]
    exact term_dvd (by simpa using Nat.sub_dvd_pow_sub_pow p 1 2)
  obtain ⟨r,hr | ⟨_,hr⟩⟩ := gap_form ht h₃ (s:=s) (by omega) (by omega)
  · exact ⟨r,hr⟩
  · have ho := hp.odd_of_ne_two (by omega)
    have h4 : 4 ∣ p^2-1 := by
      rcases ho with ⟨k,hk⟩
      refine ⟨k^2+k, ?_⟩
      rw [hk, show (2*k+1)^2 = 4*(k^2+k)+1 by ring, Nat.add_sub_cancel]
    have hev := (show 2 ∣ a 4 by decide).trans (term_dvd h4)
    have hdt : 2 ∣ 2^s := by
      rw [← hs]
      exact (dvd_pow_self 2 (by omega : t ≠ 0)).trans
        (by rw [← h]; exact term_dvd (dvd_pow_self p (by decide : 2 ≠ 0)))
    omega

private theorem order_eighteen {r s : ℕ} (hrs : r ≤ s) (h : 27 ∣ 2^s - 2^r) :
    18 ∣ s-r := by
  have hf : 2^s - 2^r = 2^r * (2^(s-r) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hrs]
  rw [hf] at h
  have hd := ((by decide : Nat.Coprime 27 2).pow_right r).dvd_of_dvd_mul_left h
  have hpow : 1 ≡ 2^(s-r) [MOD 27] :=
    (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr hd
  have hmod : 2^((s-r)%18) ≡ 1 [MOD 27] := by
    have hh : 2^(s-r) ≡ 2^((s-r)%18) [MOD 27] := by
      calc
        _ = 2^(18*((s-r)/18) + (s-r)%18) := by rw [Nat.div_add_mod]
        _ = (2^18)^((s-r)/18) * 2^((s-r)%18) := by rw [pow_add,pow_mul]
        _ ≡ 1^((s-r)/18) * 2^((s-r)%18) [MOD 27] :=
          ((by decide : 2^18 ≡ 1 [MOD 27]).pow _).mul_right _
        _ = _ := by simp
    exact (hpow.trans hh).symm
  have table : ∀ k : Fin 18, 2^k.val ≡ 1 [MOD 27] → k.val = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (table ⟨(s-r)%18,by omega⟩ hmod)

set_option maxRecDepth 16000 in
private theorem check24 : 216 ∣ a 24 := by decide +kernel

/-- The term at 24 divides the term before every prime square above nine.
Its factors 8 and 27 give simultaneous bounds on both pieces of the exponent. -/
theorem square_constraints {p t s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ht : 1 < t) (h : a p = 2^t) (hs : a (p^2) = 2^s) :
    ∃ r, 3 ≤ r ∧ r ≤ t ∧ r < s ∧ Nat.lcm t 18 ∣ s-r ∧
      a (p^2-1) = 2^r * (2^(s-r) - 1) := by
  obtain ⟨r,hr,hrt,hd,he⟩ := square_shape hp hp5 ht h hs
  have h2 : ¬ 2 ∣ p := by
    intro hh
    rcases (Nat.dvd_prime hp).mp hh with h|h <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro hh
    rcases (Nat.dvd_prime hp).mp hh with h|h <;> omega
  have h24 : 24 ∣ p^2-1 := by
    have table : ∀ i : Fin 24, ¬ 2 ∣ i.val → ¬ 3 ∣ i.val → i.val^2 % 24 = 1 := by decide
    have ht' : p^2 % 24 = 1 := by
      rw [Nat.pow_mod]
      exact table ⟨p%24, by omega⟩ (by change ¬ 2 ∣ p%24; omega)
        (by change ¬ 3 ∣ p%24; omega)
    omega
  have h216 : 216 ∣ a (p^2-1) := check24.trans (term_dvd h24)
  have hpos : 0 < a (p^2-1) := by
    have hm : 4 ≤ p^2 := by nlinarith
    exact positive _ (by omega)
  have hrs : r < s := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have heq : a (p^2-1) = 2^s - 2^r := by omega
  rw [heq] at h216
  have hd18 := order_eighteen hrs.le ((by decide : 27 ∣ 216).trans h216)
  have hsr := Nat.le_of_dvd (show 0 < s-r by omega) hd18
  have h8 : 8 ∣ 2^s := (by decide : 8 ∣ (2:ℕ)^3).trans (pow_dvd_pow 2 (by omega : 3 ≤ s))
  have hd8 : 8 ∣ 2^r := by
    have := (by decide : 8 ∣ 216).trans h216
    omega
  have hr3 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    (show 2^3 ∣ 2^r from hd8)
  refine ⟨r,hr3,hrt,hrs,Nat.lcm_dvd hd hd18,?_⟩
  rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hrs.le,heq]

/-- At an index divisible by 3, a prime-power sequence value has base 2. -/
theorem prime_power_at_multiple_of_three {n : ℕ} (hn : 3 ∣ n)
    (hp : IsPrimePow (a n)) : ∃ k : ℕ, 2 ^ k = a n := by
  have h2 : 2 ∣ a n := by
    apply dvd_trans _ (term_dvd hn)
    have h3 : a 3 = 4 := by decide
    rw [h3]
    decide
  obtain ⟨r, k, hr, _, heq⟩ := (isPrimePow_nat_iff _).mp hp
  rw [← heq] at h2
  have hr2 : 2 ∣ r := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
  have : r = 2 := by
    rcases (Nat.dvd_prime hr).mp hr2 with h | h <;> omega
  subst r
  exact ⟨k, heq⟩

/-- In the odd-index unit-increase case, the power of two has even exponent. -/
theorem power_two_exponent_even {n k : ℕ} (hn : 3 ≤ n) (hodd : ¬ 2 ∣ n)
    (hunit : a n = a (n - 1) + 1) (hp : 2 ^ k = a n) : 2 ∣ k := by
  have heven : 2 ∣ n - 1 := by omega
  have h3 : 3 ∣ a (n - 1) := by
    have htwo : a 2 = 3 := by decide
    simpa [htwo] using (term_dvd heven)
  have hmod : 2 ^ k % 3 = 1 := by rw [hp, hunit]; omega
  by_contra h
  have hk : k = 2 * (k / 2) + 1 := by omega
  have hmod2 : 2 ^ k % 3 = 2 := by
    rw [hk, pow_add, pow_mul]
    norm_num [Nat.mul_mod, Nat.pow_mod]
  omega

/-- Prime divisors of an odd index with a prime-power term must themselves have square-power-of-two terms, if the index is divisible by 3. -/
theorem prime_divisor_term_is_power_of_four {n p : ℕ}
    (h3 : 3 ∣ n) (hodd : ¬ 2 ∣ n) (hpow : IsPrimePow (a n))
    (hp : p.Prime) (hpn : p ∣ n) : ∃ j : ℕ, a p = 4 ^ j := by
  have hoddp : ¬ 2 ∣ p := fun h => hodd (dvd_trans h hpn)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hunitp : a p = a (p - 1) + 1 := OMA.A211384.prime_increment p hp3 hp
  obtain ⟨k, hk⟩ := prime_power_at_multiple_of_three h3 hpow
  have hd : a p ∣ 2 ^ k := by rw [hk]; exact term_dvd hpn
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have heven : 2 ∣ j := power_two_exponent_even hp3 hoddp hunitp hj.symm
  obtain ⟨t, ht⟩ := heven
  refine ⟨t, ?_⟩
  rw [hj, ht, pow_mul]
  norm_num

/-- A prime above 3 with an even sequence term is 11 modulo 12. -/
theorem prime_with_even_term_mod_twelve {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hterm : 2 ∣ a p) : p % 12 = 11 := by
  have hunit : a p = a (p - 1) + 1 := OMA.A211384.prime_increment p (by omega) hp
  have hprev : ¬ 2 ∣ a (p - 1) := by rw [hunit] at hterm; omega
  have hnot3pred : ¬ 3 ∣ p - 1 := by
    intro h
    have hdiv : 2 ∣ a (p - 1) := by
      apply dvd_trans _ (term_dvd h)
      have h3 : a 3 = 4 := by decide
      rw [h3]
      decide
    exact hprev hdiv
  have hnot4pred : ¬ 4 ∣ p - 1 := by
    intro h
    have hdiv : 2 ∣ a (p - 1) := by
      apply dvd_trans _ (term_dvd h)
      have h4 : a 4 = 6 := by decide
      rw [h4]
      decide
    exact hprev hdiv
  have hnot2 : ¬ 2 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have hnot3 : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have hmod3 : p % 3 = 2 := by omega
  have hmod4 : p % 4 = 3 := by omega
  omega

/-- Every prime divisor other than 3 lies in the residue class 11 mod 12. -/
theorem other_prime_divisor_mod_twelve {n p : ℕ}
    (h3 : 3 ∣ n) (hodd : ¬ 2 ∣ n) (hpow : IsPrimePow (a n))
    (hp : p.Prime) (hpn : p ∣ n) (hne : p ≠ 3) : p % 12 = 11 := by
  have hp5 : 5 ≤ p := by
    have hoddp : ¬ 2 ∣ p := fun h => hodd (dvd_trans h hpn)
    have := hp.two_le
    omega
  obtain ⟨j, hj⟩ := prime_divisor_term_is_power_of_four h3 hodd hpow hp hpn
  have hpos := positive (p - 1) (by omega)
  have hunit := OMA.A211384.prime_increment p (by omega) hp
  have hj0 : j ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at hj
    omega
  have heven : 2 ∣ a p := by
    rw [hj]
    exact dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self 4 hj0)
  exact prime_with_even_term_mod_twelve hp hp5 heven

theorem no_nine {n : ℕ} (h3 : 3 ∣ n) (hp : IsPrimePow (a n)) : ¬ 9 ∣ n := by
  intro h9
  obtain ⟨k, hk⟩ := prime_power_at_multiple_of_three h3 hp
  have h5 : 5 ∣ 2^k := by
    rw [hk]
    exact dvd_trans (show 5 ∣ a 9 by decide) (term_dvd h9)
  exact (by decide : ¬ 5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5)

theorem index_form {n : ℕ} (hn : 26 ≤ n) (h3 : 3 ∣ n) (hodd : ¬ 2 ∣ n)
    (hu : a n = a (n-1) + 1) (hp : IsPrimePow (a n)) :
    ∃ m : ℕ, n = 3*m ∧ m % 12 = 1 ∧ ¬ m.Prime ∧ 1 < m ∧
      ∀ p : ℕ, p.Prime → p ∣ m → p % 12 = 11 ∧ ∃ j : ℕ, a p = 4^j := by
  have h4 : ¬ 4 ∣ n-1 := by
    intro hq
    have h₁ := (show 2 ∣ a 4 by decide).trans (term_dvd hq)
    have h₂ := (show 2 ∣ a 3 by decide).trans (term_dvd h3)
    omega
  have h9 := no_nine h3 hp
  obtain ⟨m,hm⟩ := h3
  have hnt : ¬ 3 ∣ m := by omega
  have hf (p : ℕ) (hp' : p.Prime) (hd : p ∣ m) :
      p % 12 = 11 ∧ ∃ j : ℕ, a p = 4^j := by
    have hpn : p ∣ n := hd.trans (by rw [hm]; exact dvd_mul_left ..)
    exact ⟨other_prime_divisor_mod_twelve (by omega) hodd hp hp' hpn (by rintro rfl; contradiction),
      prime_divisor_term_is_power_of_four (by omega) hodd hp hp' hpn⟩
  have hpm : ¬ m.Prime := by
    intro h
    have := (hf m h dvd_rfl).1
    omega
  have hmod : ∀ t : ℕ, 0 < t → t ∣ m → t % 12 = 1 ∨ t % 12 = 11 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht htm
      by_cases h : t = 1
      · exact Or.inl (by omega)
      obtain ⟨q,hq,hqt⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 from h)
      have hr := (hf q hq (hqt.trans htm)).1
      have htq := Nat.div_lt_self ht hq.one_lt
      have hd := Nat.div_dvd_of_dvd hqt
      have htpos := Nat.div_pos (Nat.le_of_dvd ht hqt) hq.pos
      have ih' := ih _ htq htpos (hd.trans htm)
      have hmul : t % 12 = (q % 12 * ((t/q)%12)) % 12 := by
        rw [← Nat.mul_mod, Nat.mul_div_cancel' hqt]
      rw [hmul,hr]
      rcases ih' with h|h <;> rw [h] <;> decide
  have := hmod m (by omega) dvd_rfl
  exact ⟨m,hm,by omega,hpm,by omega,hf⟩

private theorem table_size (s : ℕ) : (terms s).size = s + 3 := by
  induction s with
  | zero => rfl
  | succ s ih => simp [terms, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem table_prefix {i t s : ℕ} (h : t ≤ s) (hi : i < t + 3) :
    (terms s)[i]? = (terms t)[i]? := by
  induction s, h using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    have hb : i < (terms s).size := by rw [table_size]; omega
    rw [terms, Array.getElem?_push_lt hb]
    simpa only [getElem?_pos (terms s) i hb] using ih

def checkResidue (steps : ℕ) : Bool :=
  let xs := terms steps
  (List.range (steps + 3)).all fun i =>
    i % 12 != 11 || (let x := xs[i]?.getD 0
                    decide (16 < x) && x % 32 != 0)

theorem checkResidue_sound {steps : ℕ} (h : checkResidue steps = true)
    {p : ℕ} (hl : p < steps + 3) (hr : p % 12 = 11) (j : ℕ) : a p ≠ 4^j := by
  have he := List.all_eq_true.mp h p (List.mem_range.mpr hl)
  have ht := table_prefix (i:=p) (t:=p-2) (s:=steps) (by omega) (by omega)
  simp only [hr, bne_self_eq_false, Bool.false_or, ht, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne] at he
  change 16 < a p ∧ a p % 32 ≠ 0 at he
  intro hpow
  rw [hpow] at he
  by_cases hsmall : j ≤ 2
  · have := Nat.pow_le_pow_right (by decide : 0 < 4) hsmall
    omega
  have hd : 32 ∣ 4^j :=
    dvd_trans (show 32 ∣ (4:ℕ)^3 by decide) (pow_dvd_pow 4 (by omega : 3 ≤ j))
  exact he.2 (Nat.mod_eq_zero_of_dvd hd)

theorem index_lower {B : ℕ} (hB : ∀ p : ℕ, p.Prime → p % 12 = 11 → p < B → ∀ j : ℕ, a p ≠ 4^j)
    {n : ℕ} (hn : 26 ≤ n) (h3 : 3 ∣ n) (hodd : ¬ 2 ∣ n)
    (hu : a n = a (n-1) + 1) (hp : IsPrimePow (a n)) : 3 * B^2 ≤ n := by
  obtain ⟨m,hm,_,hpm,hm1,hf⟩ := index_form hn h3 hodd hu hp
  have hq := Nat.minFac_prime (ne_of_gt hm1)
  obtain ⟨hr,j,hj⟩ := hf m.minFac hq (Nat.minFac_dvd m)
  have hb : B ≤ m.minFac := le_of_not_gt fun h => hB _ hq hr h j hj
  rw [hm]
  exact Nat.mul_le_mul_left 3 ((Nat.pow_le_pow_left hb 2).trans
    (Nat.minFac_sq_le_self (by omega) hpm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem certificate : checkResidue 512 = true := by decide +kernel

theorem concrete_lower {n : ℕ} (hn : 26 ≤ n) (h3 : 3 ∣ n) (hodd : ¬ 2 ∣ n)
    (hu : a n = a (n-1) + 1) (hp : IsPrimePow (a n)) : 795675 ≤ n := by
  exact index_lower (B:=515) (fun _ _ hr hl => checkResidue_sound certificate hl hr)
    hn h3 hodd hu hp

/-- The finite filter uses the first half of the sequence, together with a
universal exponent bound. The order condition holds for every divisor of p-1. -/
theorem candidate {p b j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hb : p = 2*b+1)
    (hj : a p = 4^j) :
    515 ≤ p ∧ p % 12 = 11 ∧ 16*j^2 ≤ p^3 ∧ passes b j ∧
      (∀ d : ℕ, d ∣ p-1 → orderOf (4 : ZMod (a d)) ∣ j) ∧
      (∃ u v : ℕ, u * v = a b ∧ u.Coprime v ∧ u ∣ 2^j-1 ∧ v ∣ 2^j+1 ∧
        u ≤ 2^j-1 ∧ v ≤ 2^j+1) := by
  have hf := passes_of_power hp hp5 hb hj
  have he : 2 ∣ a p := by
    have hj0 : j ≠ 0 := by
      intro h
      have := hf.1
      rw [h,pow_zero] at this
      have := positive b (by omega)
      omega
    rw [hj]
    exact (by decide : 2 ∣ 4).trans (dvd_pow_self 4 hj0)
  have hr := prime_with_even_term_mod_twelve hp hp5 he
  refine ⟨?_,hr,exponent_bound (by omega) hj,hf,fun _ hd =>
    order_constraint hp (by omega) hd hj,split_half hf (by omega)⟩
  exact le_of_not_gt fun h => checkResidue_sound certificate h hr j hj

end A211384Research
