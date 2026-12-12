import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic

/-!
# Growth of the greedy divisibility sequence A211384

Standalone file for Lean and Mathlib v4.36.0.
The initial definitions and recurrence lemmas are adapted under Apache 2.0 from
Left to Solve at revision 399367a70921e6fe29da1977f4b5a033a50376c0, statement
oeis-a211384 and reductions oeis-a211384.R1 and oeis-a211384.R1.H1.R1.

If the ratio on any fixed scale greater than four stayed bounded infinitely often,
the prime number theorem in arithmetic progressions would give intervals on
which the integer multipliers for 2, 3 and 4 are constant. These intervals force
arbitrary powers of 2 to divide terms at coprime indices. A final use of the
prime number theorem places the two divisibilities in a gap too short for both.

For scales greater than two, start instead from a large term at a power of two.
The transfer lemma uses one bounded doubling ratio per factor of two to send
a large divisor to a term at an odd index. Superpolynomial growth pays for
all the losses. The same prime gap contradiction then applies.

The results are above_two, superpolynomial and exponent_lower. They constrain
possible powers of four without excluding them.
-/
/-!
# Consecutive terms at composite indices in OEIS A211384

Source: https://oeis.org/A211384
Credit: @luciusacarr
-/

namespace OMA.S_oeis_a211384

/-- The table through index `steps + 2`, with a dummy entry at index zero.
The constraint from `d = n` is automatic. For the proper divisors, take
the least common multiple of their terms and round up strictly. -/
def terms : ℕ → Array ℕ
  | 0 => #[0, 1, 3]
  | steps + 1 =>
    let prev := terms steps
    let n := steps + 3
    let multiple := (List.range n).foldl (fun acc d =>
      if 0 < d ∧ n % d = 0 then Nat.lcm acc (prev[d]?.getD 1) else acc) 1
    let last := prev[n - 1]?.getD 0
    prev.push ((last / multiple + 1) * multiple)

def a (n : ℕ) : ℕ :=
  (terms (n - 2))[n]?.getD 0

end OMA.S_oeis_a211384
namespace OMA.A211384

open OMA.S_oeis_a211384

private theorem terms_size (k : ℕ) : (terms k).size = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem terms_one (k : ℕ) : (terms k)[1]? = some 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : 1 < (terms k).size := by rw [terms_size]; omega
    rw [terms, Array.getElem?_push_lt hlt]
    simpa only [getElem?_pos (terms k) 1 hlt] using ih

private theorem pushed_value (xs : Array ℕ) (i x : ℕ) (hi : i = xs.size) :
    (xs.push x)[i]?.getD 0 = x := by
  subst i
  rw [getElem?_pos (xs.push x) xs.size (by simp), Array.getElem_push_eq]
  rfl

private theorem prime_fold (n : ℕ) (hp : n.Prime) (xs : Array ℕ)
    (hone : xs[1]? = some 1) (ds : List ℕ) (hds : ∀ d ∈ ds, d < n) :
    ds.foldl (fun acc d =>
      if 0 < d ∧ n % d = 0 then Nat.lcm acc (xs[d]?.getD 1) else acc) 1 = 1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hlt := hds d (by simp)
    have htail : ∀ q ∈ ds, q < n := fun q hq => hds q (by simp [hq])
    rw [List.foldl_cons]
    by_cases h : 0 < d ∧ n % d = 0
    · have hd := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2)
      have : d = 1 := hd.resolve_right (ne_of_lt hlt)
      subst d
      simpa [hone, h] using ih htail
    · simpa [h] using ih htail

/-- After the special initial value at two, every prime index increases the sequence by one. -/
theorem prime_increment (n : ℕ) (hn : 3 ≤ n) (hp : n.Prime) :
    a n = a (n - 1) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hprev : k + 3 - 1 - 2 = k := by omega
  have hcurr : k + 3 - 2 = k + 1 := by omega
  have hfold := prime_fold (k + 3) hp (terms k) (terms_one k) (List.range (k + 3))
    (fun d hd => List.mem_range.mp hd)
  rw [a, a, hcurr, hprev, terms, hfold]
  rw [pushed_value _ _ _ (terms_size k).symm]
  simp [show k + 3 - 1 = k + 2 by omega]

end OMA.A211384
namespace OMA.R_oeis_a211384_R1_H1_R1

open OMA.S_oeis_a211384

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

private theorem table_entry {s i : ℕ} (hi : i < s + 3) :
    (terms s)[i]? = some (a i) := by
  have hb : i < (terms (i - 2)).size := by rw [table_size]; omega
  rw [table_prefix (show i - 2 ≤ s by omega) (by omega), a, getElem?_pos (terms (i - 2)) i hb]
  rfl

/-- The array fold in the definition rounds to the next multiple of the lcm of earlier terms. -/
theorem recurrence (n : ℕ) (hn : 3 ≤ n) :
    a n = (a (n - 1) / n.properDivisors.lcm a + 1) * n.properDivisors.lcm a := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 3 := ⟨n - 3, by omega⟩
  let step := fun (acc d : ℕ) =>
    if 0 < d ∧ (s + 3) % d = 0 then Nat.lcm acc ((terms s)[d]?.getD 1) else acc
  have spec (ds : List ℕ) (acc z : ℕ) (bounded : ∀ d ∈ ds, d < s + 3) :
      ds.foldl step acc ∣ z ↔ acc ∣ z ∧
        ∀ d ∈ ds, d ∈ (s + 3).properDivisors → a d ∣ z := by
    induction ds generalizing acc with
    | nil => simp
    | cons d ds ih =>
      have hd := bounded d (by simp)
      have ht : ∀ e ∈ ds, e < s + 3 := fun e he => bounded e (by simp [he])
      rw [List.foldl_cons, ih _ ht]
      by_cases hm : d ∈ (s + 3).properDivisors
      · have hp := Nat.pos_of_mem_properDivisors hm
        have hmod := Nat.mod_eq_zero_of_dvd (Nat.mem_properDivisors.mp hm).1
        simp [step, hp, hmod, table_entry hd, Nat.lcm_dvd_iff, (Nat.mem_properDivisors.mp hm).1, hd, and_assoc]
      · have hskip : ¬ (0 < d ∧ (s + 3) % d = 0) :=
          fun h => hm (Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.2, hd⟩)
        have hnd : ¬ d ∣ s + 3 := fun h => hm (Nat.mem_properDivisors.mpr ⟨h, hd⟩)
        simp [step, hskip, hnd]
  have eqv (z : ℕ) : (List.range (s + 3)).foldl step 1 ∣ z ↔
      (s + 3).properDivisors.lcm a ∣ z := by
    rw [spec _ _ _ (fun _ => List.mem_range.mp), Finset.lcm_dvd_iff]
    simp only [one_dvd, true_and, List.mem_range]
    exact ⟨fun h d hd => h d (Nat.mem_properDivisors.mp hd).2 hd, fun h d _ => h d⟩
  have hlcm := Nat.dvd_antisymm ((eqv _).mpr dvd_rfl) ((eqv _).mp dvd_rfl)
  have hp : (terms s)[s + 3 - 1]? = some (a (s + 3 - 1)) := table_entry (by omega)
  conv_lhs => rw [a, show s + 3 - 2 = s + 1 by omega, terms]
  change (((terms s).push ((_ / (List.range (s + 3)).foldl step 1 + 1) * _))[s + 3]?).getD 0 = _
  rw [hlcm, hp]
  simp only [Option.getD_some]
  rw [← table_size s, Array.getElem?_push_size]
  rfl

/-- Divisibility of positive indices is inherited by the sequence terms. -/
theorem term_dvd {d n : ℕ} (hd : d ∣ n) : a d ∣ a n := by
  by_cases hn : 3 ≤ n
  · have hle := Nat.le_of_dvd (by omega : 0 < n) hd
    rcases Nat.lt_or_ge d n with h | h
    · have hm := Finset.dvd_lcm (f := a) (Nat.mem_properDivisors.mpr ⟨hd, h⟩)
      rw [recurrence n hn]
      exact dvd_trans hm (dvd_mul_left _ _)
    · have heq : d = n := by omega
      simp [heq]
  · obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    · exact dvd_zero _
    · simp [Nat.eq_one_of_dvd_one hd]
    · rcases (Nat.dvd_prime Nat.prime_two).mp hd with hd | hd <;> subst d <;> decide

end OMA.R_oeis_a211384_R1_H1_R1

open Filter Finset
open scoped Topology

namespace SuperGrowth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

private def primes (q r n : ℕ) := (Ioc 0 n).filter (fun p => p.Prime ∧ p ≡ r [MOD q])

/-- PNT in progressions on every fixed proportional interval. -/
private theorem dense {q r D : ℕ} (hq : q ≠ 0) (hr : r.Coprime q) (hD : 0 < D) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, K < #(primes q r ((D+1)*n) \ primes q r (D*n)) := by
  have : NeZero q := ⟨hq⟩
  let c := (q.totient : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))
  let F (n : ℕ) := ∑ p ∈ primes q r n, Real.log p
  have hu : Tendsto (fun n : ℕ => F n / n) atTop (𝓝 c) := by
    simpa [F, primes, Function.comp_def] using
      (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop hr).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht (i : ℕ) (hi : 0 < i) : Tendsto (fun n : ℕ => i*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hi) tendsto_id
  have he : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx := ((hu.comp (ht (D+1) (by omega))).const_mul ((D:ℝ)+1)).sub
    ((hu.comp (ht D hD)).const_mul (D:ℝ))
  have hy := ((he.comp (ht (D+1) (by omega))).const_mul ((D:ℝ)+1)).const_mul (K:ℝ)
  filter_upwards [hy.eventually_lt hx (by linarith), eventually_gt_atTop 0] with n h hn
  simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  have h' : (K:ℝ) * Real.log ((D+1)*n) < F ((D+1)*n) - F (D*n) := by
    have hn' : 0 < (n:ℝ) := by positivity
    have hd' : 0 < (D:ℝ) := by positivity
    field_simp at h
    linarith
  have hsub : primes q r (D*n) ⊆ primes q r ((D+1)*n) :=
    filter_subset_filter _ (Finset.Ioc_subset_Ioc (by rfl) (Nat.mul_le_mul_right _ (by omega)))
  have hd : F ((D+1)*n) - F (D*n) =
      ∑ p ∈ primes q r ((D+1)*n) \ primes q r (D*n), Real.log p :=
    sub_eq_iff_eq_add.mpr (sum_sdiff hsub).symm
  rw [hd] at h'
  by_contra! hs
  have hh := Finset.sum_le_card_nsmul (primes q r ((D+1)*n) \ primes q r (D*n))
    (fun p => Real.log p) (Real.log ((D+1)*n)) (by
      intro p hp
      obtain ⟨hp₀,hp₁⟩ := Finset.mem_Ioc.mp
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
      exact Real.log_le_log (by positivity) (by exact_mod_cast hp₁))
  rw [nsmul_eq_mul] at hh
  exact h'.not_ge (hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ (D+1)*n from Nat.mul_pos (by omega) hn)))))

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

theorem increasing : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : 3 ≤ n+1
  · have hm : 0 < (n+1).properDivisors.lcm a := by
      apply Nat.pos_of_ne_zero
      apply Finset.lcm_ne_zero_iff.mpr
      exact fun d hd => (pos d (Nat.pos_of_mem_properDivisors hd)).ne'
    rw [recurrence _ hn,Nat.add_sub_cancel, Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ hm
  · have h : n ≤ 1 := by omega
    interval_cases n <;> decide

def Q (k n : ℕ) := a (k*n) / a n

theorem mul_Q (k n : ℕ) : Q k n * a n = a (k*n) :=
  Nat.div_mul_cancel (term_dvd (dvd_mul_left ..))

/-- In one dyadic interval, a label bounds the values of both a(n) and a(kn)
to within a small relative error. Their integer ratio must then agree. -/
private theorem close_ratio {D U V X Y i j : ℕ}
    (hxy : X ≤ Y)
    (hu : U = i*X) (hv : V = j*Y)
    (hj : j ≤ D)
    (hm : U ≤ V) (h₁ : D * (Y-X) < X) (h₂ : V-U < X) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have hh := Nat.mul_le_mul (show i+1 ≤ j by omega) hxy
    rw [Nat.add_mul,one_mul] at hh
    omega
  · exact h
  · have hh := Nat.mul_le_mul_right X (show j+1 ≤ i by omega)
    rw [Nat.add_mul,one_mul] at hh
    have hw := (Nat.mul_le_mul_right (Y-X) hj).trans_lt h₁
    rw [Nat.mul_sub] at hw
    omega

def score (D k n : ℕ) := D*a n + a (k*n)

private theorem score_mono {D k x y : ℕ} (h : x ≤ y) : score D k x ≤ score D k y :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (increasing.monotone h))
    (increasing.monotone (Nat.mul_le_mul_left _ h))

private theorem equal_ratio {C k x y : ℕ} (hc : Q k y ≤ C) (h : x ≤ y)
    (hsmall : score C k y < score C k x + a x) :
    Q k x = Q k y := by
  have h₁ := increasing.monotone h
  have h₂ := increasing.monotone (Nat.mul_le_mul_left k h)
  have h₃ := Nat.mul_le_mul_left C h₁
  unfold score at hsmall
  exact close_ratio h₁ (mul_Q k x).symm (mul_Q k y).symm hc
    h₂ (by rw [Nat.mul_sub]; omega) (by omega)

/-- A bounded factor of increase across sparse windows is enough. -/
def Slow (C s : ℕ) : Prop := ∃ D : ℕ, 0 < D ∧ ∃ᶠ n : ℕ in atTop, a (s*((D+1)*n)) ≤ C*a (D*n)

private theorem band {C s k n t p : ℕ} (hp : n < p) (hp' : p ≤ t)
    (hk : k ≤ s) (hs₀ : 1 ≤ s) (hs : a (s*t) ≤ C*a n) :
    Q k p ≤ C ∧ score C k p / a n ≤ C*C+C := by
  have hu : k*p ≤ s*t := by
    have := Nat.mul_le_mul hk hp'
    omega
  have ha := (increasing.monotone hu).trans hs
  have hb := (increasing.monotone (hp'.trans (Nat.le_mul_of_pos_left t hs₀))).trans hs
  constructor
  · apply Nat.div_le_of_le_mul
    rw [mul_comm (a p) C]
    exact ha.trans (Nat.mul_le_mul_left _ (increasing.monotone hp.le))
  · apply Nat.div_le_of_le_mul
    rw [mul_comm, Nat.add_mul, mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hb) ha

private theorem pair {q r n t : ℕ} {K : ℕ} (h :
    K+1 < #(primes q r t \ primes q r n)) (f : ℕ → ℕ)
    (hbound : ∀ p, n < p → p ≤ t → f p ≤ K) :
    ∃ u v, n < u ∧ u < v ∧ v ≤ t ∧ u ≡ r [MOD q] ∧
      v ≡ r [MOD q] ∧ v.Prime ∧ f u = f v := by
  let s := primes q r t \ primes q r n
  have mem {x : ℕ} (hx : x ∈ s) : n < x ∧ x ≤ t ∧ x ≡ r [MOD q] ∧ x.Prime := by
    simp only [s, primes] at hx
    grind
  have hf : Set.MapsTo f (↑s) ↑(Finset.range (K+1)) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (hbound p (mem hp).1 (mem hp).2.1))
  obtain ⟨u,hu,v,hv,hne,he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (by rwa [card_range]) hf
  obtain ⟨hu₁,hu₂,hru,hu₃⟩ := mem hu
  obtain ⟨hv₁,hv₂,hrv,hv₃⟩ := mem hv
  rcases hne.lt_or_gt with huv|hvu
  · exact ⟨u,v,hu₁,huv,hv₂,hru,hrv,hv₃,he⟩
  · exact ⟨v,u,hv₁,hvu,hu₂,hrv,hru,hu₃,he.symm⟩

private theorem plateau {C s q r : ℕ} (hc : Slow C s) (hq : q ≠ 0) (hr : r.Coprime q)
    (k : ℕ) (hk : k ≤ s) (hs₀ : 1 ≤ s) :
    ∃ p, 2 < p ∧ p.Prime ∧ p ≡ r [MOD q] ∧ Q k p ≤ C ∧
      ∀ x, p-q ≤ x → x ≤ p → Q k x = Q k p := by
  obtain ⟨D,hD,hc⟩ := hc
  obtain ⟨n,⟨hs,hm⟩,hn⟩ := ((hc.and_eventually
    (dense hq hr hD (C*C+C+1))).and_eventually (eventually_gt_atTop 2)).exists
  have hn' := Nat.le_mul_of_pos_left n hD
  obtain ⟨u,v,hu,huv,hv,hru,hrv,hpv,heq⟩ := pair hm (fun x => score C k x / a (D*n))
    (fun _ hx hx' => (band hx hx' hk hs₀ hs).2)
  have hqv : q ≤ v-u := Nat.le_of_dvd (by omega)
    ((Nat.modEq_iff_dvd' huv.le).mp (hru.trans hrv.symm))
  have hs' := Nat.lt_div_mul_add (a:=score C k v) (pos (D*n) (by omega))
  rw [← heq] at hs'
  have hw := Nat.div_mul_le_self (score C k u) (a (D*n))
  have hb := (band (hu.trans huv) hv hk hs₀ hs).1
  refine ⟨v,by omega,hpv,hrv,hb,?_⟩
  intro x hx hx'
  apply equal_ratio hb hx'
  have hux : u ≤ x := by omega
  have := score_mono (D:=C) (k:=k) hux
  have := increasing.monotone (hu.le.trans hux)
  omega

private theorem raise_power {p k m x j : ℕ} (hp : p.Prime)
    (hp3 : 3 ≤ p) (hp4 : 4 ∣ p-1) (hk : 2 ∣ a k) (he : Q k x = Q k p)
    (hm : 2^j ∣ a m) (hx : m ∣ x) : 2^(j+1) ∣ a (k*x) := by
  have hprev := (show 2 ∣ a 4 by decide).trans (term_dvd hp4)
  have hunit := OMA.A211384.prime_increment p hp3 hp
  have hmul : 2 ∣ Q k p * a p := by
    rw [mul_Q]
    exact hk.trans (term_dvd (dvd_mul_right ..))
  have hQ := (Nat.prime_two.dvd_mul.mp hmul).resolve_right (by omega)
  rw [← mul_Q,he,pow_succ']
  exact Nat.mul_dvd_mul hQ (hm.trans (term_dvd hx))

private theorem four_coprime {m : ℕ} (h : Odd m) : Nat.Coprime 4 m :=
  (Nat.coprime_two_left.mpr h).mul_left (Nat.coprime_two_left.mpr h)

/-- Grow the power of two at an odd index by using a prime congruent to 1 modulo 4. -/
private theorem odd_power {C : ℕ} (hc : Slow C 4) (j : ℕ) :
    ∃ m, 0 < m ∧ Odd m ∧ 2^j ∣ a m := by
  induction j with
  | zero => exact ⟨1,by decide,by decide,by simp⟩
  | succ j ih =>
    obtain ⟨m,hm,ho,hd⟩ := ih
    obtain ⟨r,hr4,hrm⟩ := Nat.chineseRemainder (four_coprime ho) 1 2
    have hr : r.Coprime (4*m) := Nat.Coprime.mul_right
      (by rw [Nat.coprime_iff_gcd_eq_one,hr4.gcd_eq]; simp)
      (by rw [Nat.coprime_iff_gcd_eq_one,hrm.gcd_eq]; exact Nat.coprime_two_left.mpr ho)
    obtain ⟨p,hp,hpr,hrp,_,hs⟩ := plateau hc (by omega : 4*m ≠ 0) hr 3 (by decide) (by decide)
    have hx : m ∣ p-2 := (Nat.modEq_iff_dvd' (by omega : 2 ≤ p)).mp
      ((hrp.of_dvd (dvd_mul_left m 4)).trans hrm).symm
    have hp4 : 4 ∣ p-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp
      ((hrp.of_dvd (dvd_mul_right 4 m)).trans hr4).symm
    have hodd : Odd (3*(p-2)) := by
      obtain ⟨t,ht⟩ := hpr.odd_of_ne_two (by omega)
      exact ⟨3*t-2,by omega⟩
    exact ⟨3*(p-2),by omega,hodd,raise_power hpr hp hp4 (by decide : 2 ∣ a 3)
      (hs (p-2) (by omega) (by omega)) hd hx⟩

private theorem avoiding_power {C : ℕ} (hc : Slow C 4) {d : ℕ} (hod : Odd d)
    (j : ℕ) : ∃ m, 0 < m ∧ m.Coprime d ∧ 4 ∣ m ∧ 2^j ∣ a m := by
  have hd : 0 < d := by obtain ⟨t,ht⟩ := hod; omega
  have h2 := Nat.coprime_two_left.mpr hod
  induction j with
  | zero => exact ⟨4,by decide,four_coprime hod,dvd_rfl,by simp⟩
  | succ j ih =>
    obtain ⟨m,hm,hcop,hm4,ha⟩ := ih
    obtain ⟨r,hrm,hrd⟩ := Nat.chineseRemainder hcop 1 2
    have hr : r.Coprime (m*d) := Nat.Coprime.mul_right
      (by rw [Nat.coprime_iff_gcd_eq_one,hrm.gcd_eq]; simp)
      (by rw [Nat.coprime_iff_gcd_eq_one,hrd.gcd_eq]; exact h2)
    obtain ⟨p,hp,hpr,hrp,_,hs⟩ := plateau hc (by positivity : m*d ≠ 0) hr 4 (by decide) (by decide)
    have hx : m ∣ p-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp
      ((hrp.of_dvd (dvd_mul_right m d)).trans hrm).symm
    have hz : (p-1).Coprime d := by
      have ht := ((hrp.of_dvd (dvd_mul_left d m)).trans hrd).sub_right
        (by omega : 1 ≤ p) (by decide : 1 ≤ 2)
      rw [Nat.coprime_iff_gcd_eq_one,ht.gcd_eq]
      simp
    have hmd : 0 < m*d := Nat.mul_pos hm hd
    exact ⟨4*(p-1),by omega,(four_coprime hod).mul_left hz,dvd_mul_right ..,
      raise_power hpr hp (hm4.trans hx) (by decide : 2 ∣ a 4)
        (hs (p-1) (by omega) (by omega)) ha hx⟩

theorem no_slow (C : ℕ) : ¬ Slow C 4 := by
  intro hc
  obtain ⟨d,hd,hod,hda⟩ := odd_power hc C
  obtain ⟨m,hm,hcop,_,hma⟩ := avoiding_power hc hod C
  obtain ⟨s,hs⟩ := hod
  have hi : 2*(s+1) ≡ 1 [MOD d] := by
    rw [show 2*(s+1) = 1+d by omega]
    exact Nat.add_mod_right _ _
  obtain ⟨r,hrm,hrd⟩ := Nat.chineseRemainder hcop 1 (s+1)
  have hr : r.Coprime (m*d) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_iff_gcd_eq_one,hrm.gcd_eq]
      simp
    · rw [Nat.coprime_iff_gcd_eq_one,hrd.gcd_eq]
      have h : (2*(s+1)).Coprime d := by rw [Nat.coprime_iff_gcd_eq_one,hi.gcd_eq]; simp
      exact h.of_dvd_left (dvd_mul_left ..)
  have hmd := Nat.mul_pos hm hd
  obtain ⟨p,hp,hpr,hrp,hrq,hEq⟩ := plateau hc hmd.ne' hr 2 (by decide) (by decide)
  have hx : m ∣ p-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp
    ((hrp.of_dvd (dvd_mul_right m d)).trans hrm).symm
  have hy : d ∣ 2*p-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2*p)).mp
    ((((hrp.of_dvd (dvd_mul_left d m)).trans hrd).mul_left 2).trans hi).symm
  have hu : 2^C ∣ a (2*(p-1)) := hma.trans (term_dvd (hx.trans (dvd_mul_left ..)))
  have hv : 2^C ∣ a (2*p-1) := hda.trans (term_dvd hy)
  have hl := increasing (show 2*(p-1) < 2*p-1 by omega)
  have hg := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (Nat.dvd_sub hv hu)
  have htop := increasing (show 2*p-1 < 2*p by omega)
  have heq := mul_Q 2 (p-1)
  rw [hEq (p-1) (by omega) (by omega)] at heq
  have hpow := Nat.lt_two_pow_self (n:=C)
  have hsum := mul_Q 2 p
  rw [OMA.A211384.prime_increment p hp hpr,Nat.mul_add,Nat.mul_one,heq] at hsum
  omega

private theorem scaled (C D : ℕ) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, C * a (D*n) < a (4*((D+1)*n)) := by
  by_contra h
  exact no_slow C ⟨D,hD,by simpa only [not_eventually,not_lt] using h⟩

/-- Uniform in the index pair. Any fixed rational scale strictly above four works. -/
theorem above_four (C u v : ℕ) (hv : 0 < v) (hu : 4*v < u) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, u*n ≤ v*m → C * a n < a m := by
  let D := 8*v
  have hD : 0 < D := by unfold D; omega
  obtain ⟨N,hN⟩ := eventually_atTop.1 (scaled C D hD)
  filter_upwards [eventually_ge_atTop (D*(N+D+2))] with n hn
  intro m hm
  have hl : N+D+2 ≤ n/D := (Nat.le_div_iff_mul_le hD).mpr (by rwa [mul_comm])
  let b := n/D+1
  have h₁ : n ≤ D*b := (Nat.lt_mul_div_succ n hD).le
  have h₂ : D*(n/D) ≤ n := Nat.mul_div_le n D
  have h₃ : 4*((D+1)*b) ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hv
    have hi := Nat.mul_le_mul_right n (show 4*v+1 ≤ u by omega)
    have hj := Nat.mul_le_mul_left (4*v+1) h₂
    have hg : 4*v*(D+1) ≤ 4*v*(n/D) := Nat.mul_le_mul_left _ (by omega)
    have he : v * (4*((D+1)*b)) + 4*v*(n/D) =
        (4*v+1)*(D*(n/D)) + 4*v*(D+1) := by
      unfold b D
      ring
    omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (increasing.monotone h₁))
    ((hN b (by unfold b; omega)).trans_le (increasing.monotone h₃))

theorem fivefold (C : ℕ) : ∀ᶠ n : ℕ in atTop, C * a n < a (5*n) := by
  filter_upwards [above_four C 5 1 (by decide) (by decide)] with n hn
  exact hn _ (by omega)

private theorem power_comparison (k : ℕ) : ∃ B, ∀ n : ℕ, 0 < n → n^k ≤ B * a n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (fivefold (10^k))
  refine ⟨(5*(N+1))^k, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h : n ≤ 5*(N+1)
    · exact (Nat.pow_le_pow_left h _).trans (Nat.le_mul_of_pos_right _ (pos n hn))
    have hlt : n/5 < n := by omega
    have hs := hN (n/5) (by omega)
    have hu := increasing.monotone (Nat.mul_div_le n 5)
    calc
      n^k ≤ (10*(n/5))^k := Nat.pow_le_pow_left (by omega) _
      _ = 10^k * (n/5)^k := mul_pow _ _ _
      _ ≤ 10^k * ((5*(N+1))^k * a (n/5)) :=
        Nat.mul_le_mul_left _ (ih _ hlt (by omega))
      _ = (5*(N+1))^k * (10^k * a (n/5)) := by ac_rfl
      _ ≤ (5*(N+1))^k * a n := Nat.mul_le_mul_left _ (hs.le.trans hu)

/-- The sequence eventually exceeds every fixed power of its index. -/
theorem superpolynomial (k : ℕ) : ∀ᶠ n : ℕ in atTop, n^k < a n := by
  obtain ⟨B,hB⟩ := power_comparison (k+1)
  filter_upwards [eventually_gt_atTop B] with n hn
  have h := hB n (by omega)
  rw [pow_succ'] at h
  by_contra! hs
  have hl : B * a n < n * n^k := (Nat.mul_le_mul_left B hs).trans_lt
    (Nat.mul_lt_mul_of_pos_right hn (pow_pos (show 0 < n by omega) k))
  exact hl.not_ge h

/-- Any exponents of powers of four on an infinite subsequence must grow
faster than every constant multiple of the logarithm of the indices. -/
theorem exponent_lower (k : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ j : ℕ, a p = 4^j → k * Nat.log 4 p < j := by
  filter_upwards [superpolynomial k, eventually_gt_atTop 0] with p hp hp0
  intro j he
  rw [he] at hp
  apply lt_of_not_ge
  intro h
  have hu := Nat.pow_le_pow_right (by decide : 0 < 4) h
  rw [mul_comm k, pow_mul] at hu
  exact hp.not_ge (hu.trans (Nat.pow_le_pow_left (Nat.pow_log_le_self 4 hp0.ne') k))

/-- Remove a factor of two from an index while losing at most one small multiplier.
The remaining odd part can be arbitrary. -/
private theorem transfer {C : ℕ} (hc : Slow C 2) (j : ℕ) :
    ∀ b : ℕ, Odd b → ∃ d t, Odd d ∧ 0 < t ∧ t ≤ C^j ∧ a (2^j*b) ∣ t * a d := by
  induction j with
  | zero =>
    intro b hb
    exact ⟨b,1,hb,by decide,by simp,by simp⟩
  | succ j ih =>
    intro b hb
    have hb' : 0 < b := by obtain ⟨v,hv⟩ := hb; omega
    let m := 2^j*b
    have hm : 0 < m := by unfold m; positivity
    obtain ⟨D,hD,hf⟩ := hc
    obtain ⟨n,hs,hn⟩ := (hf.and_eventually (eventually_ge_atTop (3*m))).exists
    let w := D*n/(2*m)+1
    let x := m*(2*w+1)
    have hw : x = (2*m)*(D*n/(2*m)) + 3*m := by unfold x w; ring
    have hl : D*n < x := by
      have hz := Nat.lt_mul_div_succ (D*n) (show 0 < 2*m by omega)
      rw [Nat.mul_add,mul_one] at hz
      omega
    have hu : x ≤ (D+1)*n := by
      have hz := Nat.mul_div_le (D*n) (2*m)
      rw [Nat.add_mul,one_mul]
      omega
    have hQ' := (band hl hu (by decide : 2 ≤ 2) (by decide) hs).1
    have hQpos : 0 < Q 2 x := by
      have hh := pos (2*x) (by omega)
      rw [← mul_Q] at hh
      exact Nat.pos_of_mul_pos_right hh
    obtain ⟨d,t,hd,ht,ht',hdiv⟩ := ih (b*(2*w+1)) (hb.mul ⟨w,rfl⟩)
    refine ⟨d, Q 2 x*t, hd, Nat.mul_pos hQpos ht,
      by rw [pow_succ']; exact Nat.mul_le_mul hQ' ht',?_⟩
    rw [← mul_assoc] at hdiv
    change a x ∣ t * a d at hdiv
    rw [mul_assoc]
    refine dvd_trans ?_ (mul_dvd_mul_left (Q 2 x) hdiv)
    rw [mul_Q]
    apply term_dvd
    rw [pow_succ',mul_assoc]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_right ..)

/-- No bounded ratios on arbitrarily late intervals with any fixed scale above two. -/
theorem no_slow_two (C : ℕ) : ¬ Slow C 2 := by
  intro hc
  obtain ⟨N,hN⟩ := eventually_atTop.1 (superpolynomial (2*C))
  let j := N+1
  let m := 2^j
  have hm : 0 < m := by unfold m; positivity
  have hbig : C^j * C < a m := by
    have hj : 1 ≤ j := by unfold j; omega
    have hmn : N ≤ m := by
      have := Nat.lt_two_pow_self (n:=j)
      unfold m j at *
      omega
    apply lt_of_le_of_lt _ (hN m hmn)
    have hz : C ≤ 2^C := (Nat.lt_two_pow_self (n:=C)).le
    have hz' := Nat.pow_le_pow_left hz j
    have hb : C ≤ (2^C)^j := hz.trans (Nat.le_self_pow (by omega) _)
    calc
      _ ≤ (2^C)^j * (2^C)^j := Nat.mul_le_mul hz' hb
      _ = m^(2*C) := by
        rw [← pow_add,← pow_mul,show 2*C = C+C by omega]
        unfold m
        rw [← pow_mul]
        congr 1
        ring
  obtain ⟨d,t,hod,ht,ht',hda⟩ := transfer hc j 1 (by decide)
  rw [mul_one] at hda
  have hd : 0 < d := by obtain ⟨y,hy⟩ := hod; omega
  have hcop : m.Coprime d := (Nat.coprime_two_left.mpr hod).pow_left j
  obtain ⟨s,hs⟩ := hod
  have hi : 2*(s+1) ≡ 1 [MOD d] := by
    rw [show 2*(s+1) = 1+d by omega]
    exact Nat.add_mod_right _ _
  obtain ⟨r,hrm,hrd⟩ := Nat.chineseRemainder hcop 1 (s+1)
  have hr : r.Coprime (m*d) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_iff_gcd_eq_one,hrm.gcd_eq]
      simp
    · rw [Nat.coprime_iff_gcd_eq_one,hrd.gcd_eq]
      have h : (2*(s+1)).Coprime d := by rw [Nat.coprime_iff_gcd_eq_one,hi.gcd_eq]; simp
      exact h.of_dvd_left (dvd_mul_left ..)
  have hmd := Nat.mul_pos hm hd
  obtain ⟨p,hp,hpr,hrp,hrq,hEq⟩ := plateau hc hmd.ne' hr 2 (by decide) (by decide)
  have hx : m ∣ p-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp
    ((hrp.of_dvd (dvd_mul_right m d)).trans hrm).symm
  have hy : d ∣ 2*p-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2*p)).mp
    ((((hrp.of_dvd (dvd_mul_left d m)).trans hrd).mul_left 2).trans hi).symm
  have hu : a m ∣ t * a (2*(p-1)) :=
    dvd_mul_of_dvd_right (term_dvd (hx.trans (dvd_mul_left ..))) t
  have hv : a m ∣ t * a (2*p-1) :=
    dvd_trans hda (mul_dvd_mul_left t (term_dvd hy))
  have hl := increasing (show 2*(p-1) < 2*p-1 by omega)
  have hg := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_left hl ht))
    (Nat.dvd_sub hv hu)
  have htop := increasing (show 2*p-1 < 2*p by omega)
  have heq := mul_Q 2 (p-1)
  rw [hEq (p-1) (by omega) (by omega)] at heq
  have hsum := mul_Q 2 p
  rw [OMA.A211384.prime_increment p hp hpr,Nat.mul_add,Nat.mul_one,heq] at hsum
  rw [← Nat.mul_sub] at hg
  have hsmall : a (2*p-1) - a (2*(p-1)) ≤ C := by omega
  exact hbig.not_ge (hg.trans (Nat.mul_le_mul ht' hsmall))

private theorem scaled_two (C D : ℕ) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, C * a (D*n) < a (2*((D+1)*n)) := by
  by_contra h
  exact no_slow_two C ⟨D,hD,by simpa only [not_eventually,not_lt] using h⟩

/-- Uniform in the index pair. Any fixed rational scale strictly above two works. -/
theorem above_two (C u v : ℕ) (hv : 0 < v) (hu : 2*v < u) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, u*n ≤ v*m → C * a n < a m := by
  let D := 4*v
  have hD : 0 < D := by unfold D; omega
  obtain ⟨N,hN⟩ := eventually_atTop.1 (scaled_two C D hD)
  filter_upwards [eventually_ge_atTop (D*(N+D+2))] with n hn
  intro m hm
  have hl : N+D+2 ≤ n/D := (Nat.le_div_iff_mul_le hD).mpr (by rwa [mul_comm])
  let b := n/D+1
  have h₁ : n ≤ D*b := (Nat.lt_mul_div_succ n hD).le
  have h₂ : D*(n/D) ≤ n := Nat.mul_div_le n D
  have h₃ : 2*((D+1)*b) ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hv
    have hi := Nat.mul_le_mul_right n (show 2*v+1 ≤ u by omega)
    have hj := Nat.mul_le_mul_left (2*v+1) h₂
    have hg : 2*v*(D+1) ≤ 2*v*(n/D) := Nat.mul_le_mul_left _ (by omega)
    have he : v * (2*((D+1)*b)) + 2*v*(n/D) =
        (2*v+1)*(D*(n/D)) + 2*v*(D+1) := by
      unfold b D
      ring
    omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (increasing.monotone h₁))
    ((hN b (by unfold b; omega)).trans_le (increasing.monotone h₃))

/-- Terms a fixed proportion below the halfway index are negligible even at exceptional primes. -/
theorem earlier_small (C u v : ℕ) (hv : 0 < v) (hu : 2*v < u) :
    ∀ᶠ b : ℕ in atTop, ∀ d j : ℕ, u*d ≤ v*(2*b) → a (2*b+1) = 4^j → C * a d < 4^j := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (above_two C u v hv hu)
  filter_upwards [eventually_ge_atTop (C*a N)] with b hb
  intro d j hd he
  rw [← he]
  by_cases hn : N ≤ d
  · exact (hN d hn (2*b) hd).trans (increasing (by omega))
  · have h := Nat.mul_le_mul_left C (increasing.monotone (le_of_not_ge hn))
    exact (h.trans hb).trans_lt (lt_of_lt_of_le (show b < 2*b+1 by omega) (increasing.id_le _))

end SuperGrowth
