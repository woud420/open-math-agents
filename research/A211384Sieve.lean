import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic

/-!
# Prime divisors of terms in A211384

For every k, almost every term has at least k distinct prime divisors
(many_factors). In particular, prime powers have natural density zero
(prime_power_zero). On primes 11 modulo 12, powers of four have relative
density zero when weighted by reciprocal primes (power_four_density).
With any fixed bound on the number of prime factors of the exponent,
counting multiplicities, the ordinary relative density is zero too
(simple_exponent_zero). Indeed each prime p dividing q-1 forces a
divisor of the exponent at q, namely the order of four modulo a(p).
Since a(p) grows, a positive order must eventually exceed any fixed
bound. The second moment estimate forces many different orders.

If d > 1 divides both a(p) and a(q) for primes p, q ≥ 3, then p cannot
divide q-1. For a fixed finite set of such p, the conditions q ≡ 1 mod p
are pairwise independent in the limit over primes q. A second moment
bound and summation by parts give zero reciprocal-weighted density.
Hence we can choose a finite set of primes p whose reciprocals have
arbitrarily large sum and whose terms each contribute a new prime outside
a prescribed finite list. Another second moment bound, this time over
integers, shows that very few indices miss all these primes. Repeat
with the new primes added to the list.

Standalone for Lean / Mathlib v4.36.0. The initial sequence definitions and
lemmas come from Left to Solve (Apache 2.0), revision
399367a70921e6fe29da1977f4b5a033a50376c0, statement oeis-a211384
and reductions oeis-a211384.R1 and oeis-a211384.R1.H1.R1.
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

namespace PrimeSieve
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

private def primes (q r n : ℕ) := (Ioc 0 n).filter (fun p => p.Prime ∧ p ≡ r [MOD q])


/-- No member of an independent family of primes can be one more than
a multiple of another member. -/
structure Independent (F : ℕ → Prop) : Prop where
  prime : ∀ {p}, F p → Nat.Prime p
  avoids : ∀ {p q}, F p → F q → ¬ q ≡ 1 [MOD p]

def E (F : ℕ → Prop) [DecidablePred F] (n : ℕ) := (Ioc 0 n).filter F

def Pr (n : ℕ) := (Ioc 0 n).filter Nat.Prime

noncomputable def w (p : ℕ) : ℝ := ((p:ℝ)-1)⁻¹

def hit (p q : ℕ) : ℝ := if q ≡ 1 [MOD p] then 1 else 0

private theorem pnt {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ => (#(primes m 1 n) : ℝ) * Real.log n / n)
      atTop (𝓝 (m.totient : ℝ)⁻¹) := by
  have : NeZero m := ⟨hm.ne'⟩
  simpa [primes, Function.comp_def] using
    (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (Nat.coprime_one_left m)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))

private theorem hit_sum (m n : ℕ) :
    (∑ q ∈ Pr n, hit m q) = (#(primes m 1 n) : ℝ) := by
  simp [hit,Pr,primes,filter_filter]

private theorem prime_count :
    Tendsto (fun n : ℕ => (#(Pr n) : ℝ) * Real.log n / n) atTop (𝓝 1) := by
  simpa [primes, Pr,Nat.ModEq, Nat.mod_one] using pnt (m:=1) (by decide)

private theorem prod_hit {p r q : ℕ} (hc : p.Coprime r) :
    hit p q * hit r q = hit (p*r) q := by
  unfold hit
  have hh := (Nat.modEq_and_modEq_iff_modEq_mul (a:=q) (b:=1) hc)
  split_ifs <;> simp_all


noncomputable def mean (f : ℕ → ℝ) (n : ℕ) := (∑ q ∈ Pr n, f q) * Real.log n / n

private theorem hit_mean {p : ℕ} (hp : p.Prime) :
    Tendsto (mean (hit p)) atTop (𝓝 (w p)) := by
  have := pnt hp.pos
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one] at this
  unfold mean
  simpa only [hit_sum,w] using this

private theorem pair_mean {p r : ℕ} (hp : p.Prime) (hr : r.Prime) :
    Tendsto (mean (fun q => hit p q * hit r q)) atTop
      (𝓝 (if p = r then w p else w p * w r)) := by
  by_cases he : p = r
  · subst r
    have ht : (fun q => hit p q * hit p q) = hit p := by
      ext q
      unfold hit
      split <;> norm_num
    rw [ht, ite_eq_left rfl]
    exact hit_mean hp
  · rw [ite_eq_right he]
    have hc := (Nat.coprime_primes hp hr).mpr he
    have ht := pnt (Nat.mul_pos hp.pos hr.pos)
    rw [Nat.totient_mul hc,Nat.totient_prime hp,Nat.totient_prime hr,
      Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_sub hr.one_lt.le,Nat.cast_one,
      mul_inv] at ht
    unfold mean
    simpa only [prod_hit hc,hit_sum,w] using ht

noncomputable def z (p q : ℕ) := hit p q - w p

private theorem centered {p r : ℕ} (hp : p.Prime) (hr : r.Prime) :
    Tendsto (mean (fun q => z p q * z r q)) atTop
      (𝓝 (if p = r then w p - w p * w p else 0)) := by
  have h := (((pair_mean hp hr).sub ((hit_mean hp).mul_const (w r))).sub
    ((hit_mean hr).mul_const (w p))).add (prime_count.mul_const (w p * w r))
  have hv : (if p = r then w p else w p * w r) - w p * w r - w r * w p +
      1 * (w p * w r) = if p = r then w p - w p * w p else 0 := by
    split <;> simp_all; ring
  rw [hv] at h
  apply h.congr'
  filter_upwards with n
  simp only [z, mean,sub_mul,mul_sub,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum]
  ring

private theorem sum_mean (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (c : ℕ → ℝ)
    (h : ∀ i ∈ S, Tendsto (mean (f i)) atTop (𝓝 (c i))) :
    Tendsto (mean (fun q => ∑ i ∈ S, f i q)) atTop (𝓝 (∑ i ∈ S, c i)) := by
  apply (tendsto_finsetSum (f:=fun i => mean (f i)) S h).congr'
  filter_upwards with n
  unfold mean
  rw [← sum_div,← sum_mul,sum_comm]

noncomputable def sqDev (S : Finset ℕ) (q : ℕ) := (∑ p ∈ S, z p q)^2

private theorem variance (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    Tendsto (mean (sqDev S)) atTop (𝓝 (∑ p ∈ S, (w p - w p * w p))) := by
  have he : sqDev S = fun q => ∑ p ∈ S, ∑ r ∈ S, z p q * z r q := by
    ext q
    simp only [sqDev,sq,sum_mul_sum]
  rw [he]
  apply sum_mean S (fun p q => ∑ r ∈ S, z p q * z r q)
  intro p hp
  simpa only [sum_ite_eq,ite_eq_left hp] using
    sum_mean S (fun r q => z p q * z r q)
      (fun r => if p = r then w p - w p * w p else 0)
      (fun r hr => centered (hs p hp) (hs r hr))


noncomputable def scale (F : ℕ → Prop) [DecidablePred F] (n : ℕ) := (#(E F n):ℝ) * Real.log n / n

theorem zero_of_large_sum {F : ℕ → Prop} [DecidablePred F] (hf : Independent F)
    (h : ∀ B : ℝ, ∃ S : Finset ℕ, (∀ p ∈ S, F p) ∧ B < ∑ p ∈ S, w p) :
    Tendsto (scale F) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro r hr
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    exact hr.trans_le (by unfold scale; positivity)
  intro r hr
  obtain ⟨S,hs,hS⟩ := h (1/r)
  let W := ∑ p ∈ S, w p
  have hw : 0 < W := lt_trans (by positivity) hS
  have hv : (∑ p ∈ S, (w p - w p*w p)) < r * W^2 := by
    have ht : 1 < r * W := by rw [mul_comm]; exact (div_lt_iff₀ hr).mp hS
    have hlt : W < r * W^2 := by nlinarith [mul_lt_mul_of_pos_right ht hw]
    exact lt_of_le_of_lt (sum_le_sum fun p _ => sub_le_self _ (mul_self_nonneg _)) hlt
  filter_upwards [(variance S (fun p hp => hf.prime (hs p hp))).eventually (gt_mem_nhds hv),
    eventually_ge_atTop 1] with n hn hn'
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn')
  have hsub : E F n ⊆ Pr n := by
    intro q hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1,hf.prime (mem_filter.mp hq).2⟩
  have he : ∀ q ∈ E F n, sqDev S q = W^2 := by
    intro q hq
    have ht (p : ℕ) (hp : p ∈ S) : z p q = -w p := by
      simp only [z,hit,ite_eq_right (hf.avoids (hs p hp) (mem_filter.mp hq).2),zero_sub]
    unfold sqDev W
    rw [sum_congr rfl ht,sum_neg_distrib,neg_sq]
  have hu := sum_le_sum_of_subset_of_nonneg (f:=sqDev S) hsub
    (fun q _ _ => sq_nonneg _)
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul] at hu
  have hv' : scale F n * W^2 ≤ mean (sqDev S) n := by
    unfold scale mean
    rw [div_mul_eq_mul_div,mul_right_comm _ (Real.log n)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu hlog) (by positivity)
  exact lt_of_mul_lt_mul_right (hv'.trans_lt hn) (sq_nonneg W)


noncomputable def harmonic (s : Finset ℕ) := ∑ p ∈ s, 1/(p:ℝ)

private theorem diverges : Tendsto (fun n => harmonic (Pr n)) atTop atTop := by
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f:={p : ℕ | p.Prime}.indicator (fun p => (1:ℝ)/p))
    (fun p => by simp only [Set.indicator]; split <;> positivity)).mp
      not_summable_one_div_on_primes
  apply (h.comp (tendsto_add_atTop_nat 1)).congr'
  filter_upwards with n
  have ht : Pr n = (range (n+1)).filter Nat.Prime := by
    ext p
    simp only [Pr,mem_filter,mem_Ioc,mem_range]
    exact ⟨fun h => ⟨by omega,h.2⟩,fun h => ⟨⟨h.2.pos,by omega⟩,h.2⟩⟩
  simp only [Function.comp_apply,harmonic,ht,sum_filter,Set.indicator,Set.mem_ofPred_eq]

private noncomputable def delta (n : ℕ) : ℝ := 1/(n:ℝ) - 1/(↑(n+1:ℕ):ℝ)

private theorem parts (S : ℕ → Prop) [DecidablePred S] (n : ℕ) :
    harmonic ((Ioc 0 (n+1)).filter S) =
    (#((Ioc 0 (n+1)).filter S) : ℝ) / (↑(n+1:ℕ):ℝ) +
    ∑ i ∈ range n, (#((Ioc 0 (i+1)).filter S):ℝ) * delta (i+1) := by
  induction n with
  | zero =>
    by_cases hs : S 1 <;>
      simp [harmonic, show Ioc 0 1 = ({1} : Finset ℕ) by ext x; simp, filter_singleton, hs]
  | succ n ih =>
    rw [show Ioc 0 (n+1+1) = insert (n+1+1) (Ioc 0 (n+1)) by
      ext x; simp; omega, sum_range_succ]
    have hn : n+1+1 ∉ (Ioc 0 (n+1)).filter S := by simp
    unfold harmonic at ih ⊢
    rw [filter_insert]
    split
    · rw [sum_insert hn,card_insert_of_notMem hn,ih]
      unfold delta
      push_cast
      ring
    · rw [ih]
      unfold delta
      ring

private theorem monotone_weight {S T : ℕ → Prop} [DecidablePred S] [DecidablePred T]
    (c B : ℝ) (h : ∀ n, (#((Ioc 0 n).filter S):ℝ) ≤ c * #((Ioc 0 n).filter T) + B)
    (n : ℕ) :
    harmonic ((Ioc 0 (n+1)).filter S) ≤ c * harmonic ((Ioc 0 (n+1)).filter T) + B := by
  rw [parts,parts]
  have h1 := div_le_div_of_nonneg_right (h (n+1)) (by positivity : (0:ℝ) ≤ ↑(n+1:ℕ))
  have h2 := sum_le_sum (s:=range n) (fun i _ =>
    mul_le_mul_of_nonneg_right (h (i+1)) (show 0 ≤ delta (i+1) by
      unfold delta
      apply sub_nonneg.mpr
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.le_succ _))
  have hδ : ∑ i ∈ range n, delta (i+1) = 1 - 1/(↑(n+1:ℕ):ℝ) := by
    simpa only [delta,zero_add,Nat.cast_one,div_one] using
      sum_range_sub' (fun i => (1:ℝ)/↑(i+1:ℕ)) n
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,hδ] at h2
  exact (add_le_add h1 h2).trans (by apply le_of_eq; ring)


theorem weighted_density {F : ℕ → Prop} [DecidablePred F] (hf : Independent F) :
    Tendsto (fun n => harmonic (E F n) / harmonic (Pr n)) atTop (𝓝 0) := by
  have hp (s : Finset ℕ) : 0 ≤ harmonic s := sum_nonneg (fun _ _ => by positivity)
  apply tendsto_order.2
  constructor
  · intro r hr
    exact Eventually.of_forall fun n => hr.trans_le (div_nonneg (hp _) (hp _))
  intro r hr
  have hr' : 0 < r/2 := half_pos hr
  suffices ∃ B : ℝ, ∀ n, harmonic (E F (n+1)) ≤ r/2 * harmonic (Pr (n+1)) + B by
    obtain ⟨B,hB⟩ := this
    filter_upwards [diverges.eventually (eventually_gt_atTop (B/(r/2))),
      diverges.eventually (eventually_gt_atTop 0),eventually_ge_atTop 1] with n hn hn' hn1
    have hsmall := (div_lt_iff₀ hr').mp hn
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    apply (div_lt_iff₀ hn').mpr
    change B < harmonic (Pr (m+1)) * (r/2) at hsmall
    linarith [hB m]
  by_cases hb : ∀ B : ℝ, ∃ S : Finset ℕ, (∀ p ∈ S, F p) ∧ B < ∑ p ∈ S, w p
  · have hlt := (zero_of_large_sum hf hb).eventually_lt (prime_count.const_mul (r/2))
      (by linarith)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hlt
    refine ⟨N,fun n => monotone_weight (S:=F) (T:=Nat.Prime) (r/2) N ?_ n⟩
    intro k
    change (#(E F k):ℝ) ≤ r/2 * #(Pr k) + N
    by_cases hk : N ≤ k
    · have ht := hN k hk
      unfold scale at ht
      have hlog : 0 ≤ Real.log k := by
        cases k with
        | zero => simp
        | succ i => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos i)
      apply le_add_of_le_of_nonneg _ (by positivity)
      apply le_of_lt
      apply lt_of_mul_lt_mul_right _ (div_nonneg hlog (Nat.cast_nonneg k))
      simpa only [mul_assoc, mul_div_assoc] using ht
    · have hle : #(E F k) ≤ N := (card_filter_le _ _).trans (by simp; omega)
      exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast hle)
  · push Not at hb
    obtain ⟨B,hB⟩ := hb
    refine ⟨B,fun n => ?_⟩
    apply le_add_of_nonneg_of_le (mul_nonneg hr'.le (hp _))
    refine le_trans (sum_le_sum ?_) (hB (E F (n+1)) (fun _ h => (mem_filter.mp h).2))
    intro p hp'
    have hpos : (1:ℝ) < p := by exact_mod_cast (hf.prime (mem_filter.mp hp').2).one_lt
    unfold w
    rw [← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)


/-- Every fixed divisor of the term gives an independent family of primes. -/
def HasFactor (d p : ℕ) : Prop := p.Prime ∧ 3 ≤ p ∧ d ∣ a p

instance (d p : ℕ) : Decidable (HasFactor d p) := by unfold HasFactor; infer_instance

theorem independent_factor {d : ℕ} (hd : 1 < d) : Independent (HasFactor d) := by
  refine ⟨fun h => h.1,?_⟩
  intro p q hp hq he
  have hdiv := (Nat.modEq_iff_dvd' (show 1 ≤ q by have := hq.2.1; omega)).mp he.symm
  have ht := hp.2.2.trans (term_dvd hdiv)
  have hu := OMA.A211384.prime_increment q hq.2.1 hq.1
  have hv : d ∣ a (q-1)+1 := hu ▸ hq.2.2
  have := (Nat.dvd_add_right ht).mp hv
  exact hd.ne' (Nat.eq_one_of_dvd_one this)

theorem divisor_density {d : ℕ} (hd : 1 < d) :
    Tendsto (fun n => harmonic (E (HasFactor d) n) / harmonic (Pr n)) atTop (𝓝 0) :=
  weighted_density (independent_factor hd)

def progression (n : ℕ) := primes 12 11 n

private theorem cover : ∃ B : ℝ, ∀ n, harmonic (Pr (n+1)) ≤ 5 * harmonic (progression (n+1)) + B := by
  have ht : Tendsto (fun n : ℕ => (#(progression n) : ℝ) * Real.log n / n)
      atTop (𝓝 (1/4 : ℝ)) := by
    have hφ : Nat.totient 12 = 4 := by decide
    simpa [progression, primes, hφ, Function.comp_def,one_div] using
      (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (by decide : Nat.Coprime 11 12)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (prime_count.eventually_lt (ht.const_mul 5) (by norm_num))
  refine ⟨N,fun n => monotone_weight (S:=Nat.Prime)
    (T:=fun p => p.Prime ∧ p ≡ 11 [MOD 12]) 5 N ?_ n⟩
  intro k
  change (#(Pr k):ℝ) ≤ 5 * #(progression k) + N
  by_cases hk : N ≤ k
  · have hlog : 0 ≤ Real.log k := by
      cases k with
      | zero => simp
      | succ i => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos i)
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_of_lt
    apply lt_of_mul_lt_mul_right _ (div_nonneg hlog (Nat.cast_nonneg k))
    simpa only [mul_assoc,mul_div_assoc] using hN k hk
  · have hle : #(Pr k) ≤ N := (card_filter_le _ _).trans (by simp; omega)
    exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast hle)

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

private theorem harm_nn (S : Finset ℕ) : 0 ≤ harmonic S := by
  unfold harmonic
  exact sum_nonneg fun _ _ => by positivity

private theorem prog_density (X : ℕ → Finset ℕ)
    (hx : Tendsto (fun n => harmonic (X n) / harmonic (Pr n)) atTop (𝓝 0)) :
    Tendsto (fun n => harmonic (X n) / harmonic (progression n)) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := cover
  apply tendsto_order.2
  constructor
  · intro r hr
    exact Eventually.of_forall fun n => hr.trans_le (div_nonneg (harm_nn _) (harm_nn _))
  intro r hr
  filter_upwards [diverges.eventually (eventually_gt_atTop (max 0 (2*B))),
    eventually_ge_atTop 1,hx.eventually (gt_mem_nhds (show 0 < r/10 by positivity))]
    with n hn hn' hw
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  obtain ⟨hp,hp'⟩ := max_lt_iff.mp hn
  have hlt : harmonic (Pr (m+1)) < 10 * harmonic (progression (m+1)) := by linarith [hB m]
  have hu := (div_lt_iff₀ hp).mp hw
  apply (div_lt_iff₀ (show 0 < harmonic (progression (m+1)) by linarith)).mpr
  linarith [mul_lt_mul_of_pos_left hlt hr]

noncomputable def candidates (n : ℕ) : Finset ℕ := by
  classical
  exact (progression n).filter (fun p => ∃ j : ℕ, a p = 4^j)

private theorem candidates_sub (n : ℕ) : candidates n ⊆ E (HasFactor 2) n := by
  classical
  intro p hp
  obtain ⟨hp',j,hj⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hp'
  have h4 : 3 ≤ p := by
    change p % 12 = 11 % 12 at h₃
    omega
  have hpos := pos (p-1) (by omega)
  have hj' : j ≠ 0 := by
    intro he
    rw [he,pow_zero,OMA.A211384.prime_increment p h4 h₂] at hj
    omega
  refine mem_filter.mpr ⟨h₁,h₂,h4,?_⟩
  rw [hj]
  exact (by decide : 2 ∣ 4).trans (dvd_pow_self 4 hj')

/-- Among primes 11 modulo 12 the reciprocal-weighted proportion giving
a power of four tends to zero. -/
theorem power_four_density :
    Tendsto (fun n => harmonic (candidates n) / harmonic (progression n)) atTop (𝓝 0) := by
  apply prog_density
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (divisor_density (d:=2) (by decide)) (fun _ => div_nonneg (harm_nn _) (harm_nn _)) ?_
  intro n
  apply div_le_div_of_nonneg_right _ (harm_nn _)
  exact sum_le_sum_of_subset_of_nonneg (candidates_sub n) (fun _ _ _ => by positivity)


/-- An arbitrarily large sum of reciprocals remains when restricting to
prime indices whose terms have a factor outside T. -/
theorem fresh_primes (T : Finset ℕ) (B : ℝ) :
    ∃ S : Finset ℕ, B < harmonic S ∧ ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧
      ∃ r, r ∈ (a p).primeFactors ∧ r ∉ T := by
  let U := T.filter Nat.Prime
  let X := fun n => U.biUnion (fun d => E (HasFactor d) n)
  have hsmall : Tendsto (fun n => (∑ d ∈ U, harmonic (E (HasFactor d) n)) / harmonic (Pr n))
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum (f:=fun d n => harmonic (E (HasFactor d) n) / harmonic (Pr n))
      (a:=fun _ => (0:ℝ)) U (fun d hd => divisor_density (mem_filter.mp hd).2.one_lt)
    simpa only [sum_div,sum_const_zero] using h
  obtain ⟨n,hn,hn',ht⟩ := ((diverges.eventually (eventually_gt_atTop (2*(B+1)))).and
    ((diverges.eventually (eventually_gt_atTop 0)).and
      (hsmall.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))))).exists
  have hX : harmonic (X n) ≤ ∑ d ∈ U, harmonic (E (HasFactor d) n) := by
    unfold harmonic X
    generalize U = V
    induction V using Finset.induction_on with
    | empty => simp
    | @insert d V hd ih =>
      rw [biUnion_insert,sum_insert hd]
      exact (le_of_le_of_eq (le_add_of_nonneg_right
        (sum_nonneg (s:=E (HasFactor d) n ∩ V.biUnion (fun r => E (HasFactor r) n))
          (f:=fun p : ℕ => 1/(p:ℝ)) (fun _ _ => by positivity))) sum_union_inter).trans
            (add_le_add le_rfl ih)
  let Y := insert 2 (X n)
  have hY : harmonic Y ≤ 1 + harmonic (X n) := by
    unfold Y harmonic
    by_cases h2 : 2 ∈ X n
    · rw [insert_eq_of_mem h2]; linarith
    · rw [sum_insert h2]; norm_num
  have hdiff : harmonic (Pr n) ≤ harmonic (Pr n \ Y) + harmonic Y := by
    have hsub : Pr n ⊆ (Pr n \ Y) ∪ Y := by intro p hp; simp; tauto
    apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
    unfold harmonic
    exact le_of_le_of_eq (le_add_of_nonneg_right
      (sum_nonneg (s:=(Pr n \ Y) ∩ Y) (f:=fun p : ℕ => 1/(p:ℝ)) (fun _ _ => by positivity)))
      sum_union_inter
  refine ⟨Pr n \ Y,?_,?_⟩
  · have hlt := (div_lt_iff₀ hn').mp ht
    linarith
  intro p hp
  obtain ⟨hpp,hpy⟩ := mem_sdiff.mp hp
  obtain ⟨_,hp⟩ := mem_filter.mp hpp
  have hp2 : p ≠ 2 := fun he => hpy (mem_insert.mpr (Or.inl he))
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  refine ⟨hp,hp3,?_⟩
  have hpa : 1 < a p := by
    rw [OMA.A211384.prime_increment p hp3 hp]
    have := pos (p-1) (by omega)
    omega
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hpa)
  refine ⟨r,Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩,?_⟩
  intro hrt
  exact hpy (mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨hrt,hr⟩,
    mem_filter.mpr ⟨(mem_filter.mp hpp).1,hp,hp3,hd⟩⟩)))


def multiple (p i : ℕ) : ℝ := if p ∣ i+1 then 1 else 0

noncomputable def avg (f : ℕ → ℝ) (n : ℕ) := (∑ i ∈ range n, f i) / n

noncomputable def weight (p : ℕ) : ℝ := 1/(p:ℝ)

private theorem avg_multiple {p : ℕ} (hp : 0 < p) :
    Tendsto (avg (multiple p)) atTop (𝓝 (weight p)) := by
  have he : avg (multiple p) = fun n => (↑(n/p:ℕ):ℝ) / n := by
    ext n
    simp only [avg,multiple,← Nat.card_multiples,card_filter]
    push_cast
    rfl
  rw [he]
  have ht : Tendsto (fun n : ℕ => weight p - 1/(n:ℝ)) atTop (𝓝 (weight p)) := by
    simpa using (tendsto_const_nhds (x:=weight p)).sub tendsto_one_div_atTop_nhds_zero_nat
  refine ht.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hp' : (0:ℝ) < p := by exact_mod_cast hp
    have hh : (n:ℝ) < ↑(n/p:ℕ) * (p:ℝ) + p := by exact_mod_cast Nat.lt_div_mul_add hp
    unfold weight
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hp' : (0:ℝ) < p := by exact_mod_cast hp
    unfold weight
    field_simp
    exact_mod_cast Nat.div_mul_le_self n p

private theorem avg_one : Tendsto (avg (fun _ => 1)) atTop (𝓝 1) := by
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [avg,hn.ne']

private theorem avg_pair {p r : ℕ} (hp : p.Prime) (hr : r.Prime) :
    Tendsto (avg (fun i => multiple p i * multiple r i)) atTop
      (𝓝 (if p = r then weight p else weight p * weight r)) := by
  by_cases he : p = r
  · subst r
    have ht : (fun q => multiple p q * multiple p q) = multiple p := by
      ext q
      unfold multiple
      split <;> norm_num
    rw [ht,ite_eq_left rfl]
    exact avg_multiple hp.pos
  · have hc := (Nat.coprime_primes hp hr).mpr he
    have ht : (fun q => multiple p q * multiple r q) = multiple (p*r) := by
      ext q
      have hi : p*r ∣ q+1 ↔ p ∣ q+1 ∧ r ∣ q+1 :=
        ⟨fun h => ⟨(dvd_mul_right ..).trans h,(dvd_mul_left ..).trans h⟩,
          fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      unfold multiple
      split_ifs <;> simp_all
    rw [ht,ite_eq_right he]
    simpa [weight,mul_inv,mul_comm] using avg_multiple (Nat.mul_pos hp.pos hr.pos)


noncomputable def deviation (p q : ℕ) := multiple p q - weight p

private theorem centered_int {p r : ℕ} (hp : p.Prime) (hr : r.Prime) :
    Tendsto (avg (fun q => deviation p q * deviation r q)) atTop
      (𝓝 (if p = r then weight p - weight p * weight p else 0)) := by
  have h := (((avg_pair hp hr).sub ((avg_multiple hp.pos).mul_const (weight r))).sub
    ((avg_multiple hr.pos).mul_const (weight p))).add (avg_one.mul_const (weight p * weight r))
  have hv : (if p = r then weight p else weight p * weight r) - weight p * weight r - weight r * weight p +
      1 * (weight p * weight r) = if p = r then weight p - weight p * weight p else 0 := by
    split <;> simp_all; ring
  rw [hv] at h
  apply h.congr'
  filter_upwards with n
  simp only [deviation, avg,sub_mul,mul_sub,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum]
  ring

private theorem sum_avg (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (c : ℕ → ℝ)
    (h : ∀ i ∈ S, Tendsto (avg (f i)) atTop (𝓝 (c i))) :
    Tendsto (avg (fun q => ∑ i ∈ S, f i q)) atTop (𝓝 (∑ i ∈ S, c i)) := by
  apply (tendsto_finsetSum (f:=fun i => avg (f i)) S h).congr'
  filter_upwards with n
  unfold avg
  rw [← sum_div,sum_comm]

noncomputable def sqInt (S : Finset ℕ) (q : ℕ) := (∑ p ∈ S, deviation p q)^2

private theorem variance_int (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    Tendsto (avg (sqInt S)) atTop (𝓝 (∑ p ∈ S, (weight p - weight p * weight p))) := by
  have he : sqInt S = fun q => ∑ p ∈ S, ∑ r ∈ S, deviation p q * deviation r q := by
    ext q
    simp only [sqInt,sq,sum_mul_sum]
  rw [he]
  apply sum_avg S (fun p q => ∑ r ∈ S, deviation p q * deviation r q)
  intro p hp
  simpa only [sum_ite_eq,ite_eq_left hp] using
    sum_avg S (fun r q => deviation p q * deviation r q)
      (fun r => if p = r then weight p - weight p * weight p else 0)
      (fun r hr => centered_int (hs p hp) (hs r hr))


def missed (S : Finset ℕ) (n : ℕ) := (range n).filter (fun i => ∀ p ∈ S, ¬ p ∣ i+1)

private theorem partial_sieve {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    {ε : ℝ} (he : 0 < ε) (hw : 1/ε < harmonic S) :
    ∀ᶠ n : ℕ in atTop, (#(missed S n):ℝ) / n < ε := by
  let W := harmonic S
  have hpos : 0 < W := lt_trans (by positivity) hw
  have hv : (∑ p ∈ S, (weight p - weight p * weight p)) < ε * W^2 := by
    have ht : 1 < ε * W := by rw [mul_comm]; exact (div_lt_iff₀ he).mp hw
    have hlt : W < ε * W^2 := by nlinarith [mul_lt_mul_of_pos_right ht hpos]
    exact lt_of_le_of_lt (sum_le_sum fun p _ => sub_le_self _ (mul_self_nonneg _)) hlt
  filter_upwards [(variance_int S hs).eventually (gt_mem_nhds hv)] with n hn
  have heq : ∀ i ∈ missed S n, sqInt S i = W^2 := by
    intro i hi
    have ht (p : ℕ) (hp : p ∈ S) : deviation p i = -weight p := by
      simp only [deviation,multiple,ite_eq_right ((mem_filter.mp hi).2 p hp),zero_sub]
    unfold sqInt
    rw [sum_congr rfl ht,sum_neg_distrib,neg_sq]
    rfl
  have hu := sum_le_sum_of_subset_of_nonneg (f:=sqInt S)
    (show missed S n ⊆ range n from filter_subset ..) (fun _ _ _ => sq_nonneg _)
  rw [sum_congr rfl heq,sum_const,nsmul_eq_mul] at hu
  have hv' : (#(missed S n):ℝ) / n * W^2 ≤ avg (sqInt S) n := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hu (by positivity)
  exact lt_of_mul_lt_mul_right (hv'.trans_lt hn) (sq_nonneg W)

def few (k : ℕ) (T : Finset ℕ) (n : ℕ) :=
  (range n).filter (fun i => #((a (i+1)).primeFactors \ T) < k)


private theorem few_subset {S T : Finset ℕ} {k n : ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ∃ r, r ∈ (a p).primeFactors ∧ r ∉ T) :
    few (k+1) T n ⊆ missed S n ∪ few k (T ∪ S.biUnion (fun p => (a p).primeFactors)) n := by
  intro i hi
  obtain ⟨hi,hfew⟩ := mem_filter.mp hi
  by_cases hmiss : ∀ p ∈ S, ¬ p ∣ i+1
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,hmiss⟩))
  push Not at hmiss
  obtain ⟨p,hp,hd⟩ := hmiss
  obtain ⟨_,_,r,hr,hrt⟩ := hs p hp
  have hr' : r ∈ (a (i+1)).primeFactors :=
    Nat.primeFactors_mono (term_dvd hd) (pos _ (by omega)).ne' hr
  let T' := T ∪ S.biUnion (fun p => (a p).primeFactors)
  have hrT' : r ∈ T' := mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨p,hp,hr⟩))
  have hlt : #((a (i+1)).primeFactors \ T') < #((a (i+1)).primeFactors \ T) := by
    apply card_lt_card
    refine ⟨sdiff_subset_sdiff (Subset.refl _) subset_union_left,?_⟩
    intro h
    exact (mem_sdiff.mp (h (mem_sdiff.mpr ⟨hr',hrt⟩))).2 hrT'
  exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,by change #((a (i+1)).primeFactors \ T') < k; omega⟩))

/-- For any fixed k and any fixed finite set of primes T, the indices
whose terms have fewer than k distinct prime factors outside T have
natural density zero. The counting range is 1 through n. -/
theorem many_factors (k : ℕ) (T : Finset ℕ) :
    Tendsto (fun n : ℕ => (#(few k T n):ℝ) / n) atTop (𝓝 0) := by
  induction k generalizing T with
  | zero => simp [few]
  | succ k ih =>
    apply tendsto_order.2
    constructor
    · intro ε hε
      exact Eventually.of_forall (fun _ => hε.trans_le (by positivity))
    intro ε hε
    obtain ⟨S,hW,hs⟩ := fresh_primes T (1/(ε/2))
    let T' := T ∪ S.biUnion (fun p => (a p).primeFactors)
    filter_upwards [partial_sieve (fun p hp => (hs p hp).1) (half_pos hε) hW,
      (ih T').eventually (gt_mem_nhds (half_pos hε))] with n hn hn'
    have h : #(few (k+1) T n) ≤ #(missed S n) + #(few k T' n) :=
      (card_le_card (few_subset hs)).trans (card_union_le ..)
    have ha : (#(few (k+1) T n):ℝ) / n ≤ (#(missed S n):ℝ) / n + (#(few k T' n):ℝ) / n := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
    linarith

def powers (n : ℕ) := (range n).filter (fun i => IsPrimePow (a (i+1)))

theorem prime_power_zero :
    Tendsto (fun n : ℕ => (#(powers n):ℝ) / n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (many_factors 2 ∅) (fun _ => by positivity) ?_
  intro n
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,by simp [isPrimePow_iff_card_primeFactors_eq_one.mp hp]⟩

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

/-- Primes q for which no member of S divides q-1. -/
def avoided (S : Finset ℕ) (n : ℕ) := (Pr n).filter (fun q => ∀ p ∈ S, ¬ q ≡ 1 [MOD p])

private theorem miss_prime {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime)
    {r : ℝ} (hr : 0 < r) (hS : 1/r < ∑ p ∈ S, w p) :
    ∀ᶠ n : ℕ in atTop, (#(avoided S n):ℝ) * Real.log n / n < r := by
  let W := ∑ p ∈ S, w p
  have hw : 0 < W := lt_trans (by positivity) hS
  have hv : (∑ p ∈ S, (w p - w p*w p)) < r * W^2 := by
    have ht : 1 < r * W := by rw [mul_comm]; exact (div_lt_iff₀ hr).mp hS
    have hlt : W < r * W^2 := by nlinarith [mul_lt_mul_of_pos_right ht hw]
    exact lt_of_le_of_lt (sum_le_sum fun p _ => sub_le_self _ (mul_self_nonneg _)) hlt
  filter_upwards [(variance S hs).eventually (gt_mem_nhds hv),
    eventually_ge_atTop 1] with n hn hn'
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn')
  have hsub : avoided S n ⊆ Pr n := filter_subset ..
  have he : ∀ q ∈ avoided S n, sqDev S q = W^2 := by
    intro q hq
    have ht (p : ℕ) (hp : p ∈ S) : z p q = -w p := by
      simp only [z,hit,ite_eq_right ((mem_filter.mp hq).2 p hp),zero_sub]
    unfold sqDev W
    rw [sum_congr rfl ht,sum_neg_distrib,neg_sq]
  have hu := sum_le_sum_of_subset_of_nonneg (f:=sqDev S) hsub
    (fun q _ _ => sq_nonneg _)
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul] at hu
  have hv' : (#(avoided S n):ℝ) * Real.log n / n * W^2 ≤ mean (sqDev S) n := by
    unfold mean
    rw [div_mul_eq_mul_div,mul_right_comm _ (Real.log n)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu hlog) (by positivity)
  exact lt_of_mul_lt_mul_right (hv'.trans_lt hn) (sq_nonneg W)


private theorem more_orders (T : Finset ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧
      ∀ t ∈ T, 0 < t → ¬ a p ∣ 4^t-1) ∧
      ∀ᶠ n : ℕ in atTop, (#(avoided S n):ℝ) * Real.log n / n < ε := by
  let m := 4^(T.sup id)+3
  obtain ⟨n,hn⟩ := (diverges.eventually (eventually_gt_atTop (1/ε + harmonic (range m)))).exists
  let S := Pr n \ range m
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 3 ≤ p ∧ ∀ t ∈ T, 0 < t → ¬ a p ∣ 4^t-1 := by
    obtain ⟨hp',hpm⟩ := mem_sdiff.mp hp
    have hm : 4^(T.sup id)+3 ≤ p := le_of_not_gt fun h => hpm (mem_range.mpr h)
    refine ⟨(mem_filter.mp hp').2,(Nat.le_add_left ..).trans hm,?_⟩
    intro t ht ht' hd
    have ht1 : 1 < (4:ℕ)^t := one_lt_pow₀ (by decide) ht'.ne'
    have hu := Nat.le_of_dvd (by omega : 0 < 4^t-1) hd
    have hl : p ≤ a p := increasing.id_le _
    have ht2 := Nat.pow_le_pow_right (by decide : 0 < 4)
      (show t ≤ T.sup id from le_sup (f:=id) ht)
    omega
  refine ⟨S,hs,miss_prime (fun p hp => (hs p hp).1) he ?_⟩
  have hsub : Pr n ⊆ S ∪ range m := by intro p hp; simp [S]; tauto
  have hsum : harmonic (Pr n) ≤ harmonic S + harmonic (range m) := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
    unfold harmonic
    exact le_of_le_of_eq (le_add_of_nonneg_right
      (sum_nonneg (s:=S ∩ range m) (f:=fun p : ℕ => 1/(p:ℝ)) (fun _ _ => by positivity)))
      sum_union_inter
  refine lt_of_lt_of_le (show 1/ε < harmonic S by linarith) ?_
  refine sum_le_sum fun p hp => ?_
  have h : (1:ℝ) < p := by exact_mod_cast (hs p hp).1.one_lt
  unfold w
  rw [← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

noncomputable def ord (p : ℕ) := orderOf (4 : ZMod (a p))

private theorem ord_dvd {p j q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (he : a q = 4^j) (hp : q ≡ 1 [MOD p]) : 0 < ord p ∧ ord p ∣ j := by
  have hd := (Nat.modEq_iff_dvd' (show 1 ≤ q by omega)).mp hp.symm
  have hu := OMA.A211384.prime_increment q hq3 hq
  have hdiv : a p ∣ 4^j-1 := by rw [← he,hu,Nat.add_sub_cancel]; exact term_dvd hd
  have hm : 1 ≡ 4^j [MOD a p] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow j 4 (by decide))).mpr hdiv
  have ht : ord p ∣ j := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    simpa using ((ZMod.natCast_eq_natCast_iff 1 (4^j) (a p)).mpr hm).symm
  have hj : 0 < j := by
    by_contra! hz
    have hl : q ≤ a q := increasing.id_le q
    rw [show j = 0 by omega,pow_zero] at he
    omega
  exact ⟨Nat.pos_of_dvd_of_pos ht hj,ht⟩

private theorem ord_mod (p : ℕ) : a p ∣ 4^(ord p)-1 := by
  have he : (4 : ZMod (a p)) ^ ord p = 1 := pow_orderOf_eq_one _
  have hm : 1 ≡ 4^(ord p) [MOD a p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using he.symm)
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ 4 (by decide))).mp hm


noncomputable def limited (k : ℕ) (T : Finset ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (progression n).filter (fun p => ∃ j : ℕ, a p = 4^j ∧ #(j.divisors \ T) < k)

private theorem limited_subset {S T : Finset ℕ} {k n : ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ∀ t ∈ T, 0 < t → ¬ a p ∣ 4^t-1) :
    limited (k+1) T n ⊆ avoided S n ∪ limited k (T ∪ S.image ord) n := by
  classical
  intro q hq
  obtain ⟨hqp,j,he,hfew⟩ := mem_filter.mp hq
  obtain ⟨hqn,hq',h11⟩ := mem_filter.mp hqp
  have hq3 : 3 ≤ q := by change q%12 = 11%12 at h11; omega
  by_cases hm : ∀ p ∈ S, ¬ q ≡ 1 [MOD p]
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hqn,hq'⟩,hm⟩))
  push Not at hm
  obtain ⟨p,hp,hd⟩ := hm
  obtain ⟨hpos,ho⟩ := ord_dvd hq' hq3 he hd
  have hnot : ord p ∉ T := fun h => (hs p hp).2.2 _ h hpos (ord_mod p)
  have hj : j ≠ 0 := by
    intro hj
    have : q ≤ a q := increasing.id_le q
    rw [hj,pow_zero] at he
    omega
  have hlt : #(j.divisors \ (T ∪ S.image ord)) < #(j.divisors \ T) := by
    apply card_lt_card
    refine ⟨sdiff_subset_sdiff (Subset.refl _) subset_union_left,?_⟩
    intro h
    exact (mem_sdiff.mp (h (mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨ho,hj⟩,hnot⟩))).2
      (mem_union.mpr (Or.inr (mem_image_of_mem _ hp)))
  exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hqp,j,he,by omega⟩))

private theorem limited_scale (k : ℕ) (T : Finset ℕ) :
    Tendsto (fun n : ℕ => (#(limited k T n):ℝ) * Real.log n / n) atTop (𝓝 0) := by
  classical
  induction k generalizing T with
  | zero => simp [limited]
  | succ k ih =>
    apply tendsto_order.2
    constructor
    · intro ε hε
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      exact hε.trans_le (by positivity)
    intro ε hε
    obtain ⟨S,hs,hW⟩ := more_orders T (half_pos hε)
    let T' := T ∪ S.image ord
    filter_upwards [hW,(ih T').eventually (gt_mem_nhds (half_pos hε)),
      eventually_ge_atTop 1] with n hn hn' hn1
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    have h : #(limited (k+1) T n) ≤ #(avoided S n) + #(limited k T' n) :=
      (card_le_card (limited_subset hs)).trans (card_union_le ..)
    have ha : (#(limited (k+1) T n):ℝ) * Real.log n / n ≤
        (#(avoided S n):ℝ) * Real.log n / n + (#(limited k T' n):ℝ) * Real.log n / n := by
      rw [← add_div,← add_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast h) hlog) (by positivity)
    linarith


private theorem relative (X : ℕ → Finset ℕ)
    (h : Tendsto (fun n : ℕ => (#(X n):ℝ) * Real.log n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (#(X n):ℝ) / #(progression n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (#(progression n) : ℝ) * Real.log n / n)
      atTop (𝓝 (1/4 : ℝ)) := by
    have hφ : Nat.totient 12 = 4 := by decide
    simpa [progression, primes, hφ, Function.comp_def,one_div] using
      (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (by decide : Nat.Coprime 11 12)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hv := h.div ht (by norm_num : (1/4 : ℝ) ≠ 0)
  rw [zero_div] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hh : Real.log n / n ≠ 0 := by have := Real.log_pos hn'; positivity
  simp only [Pi.div_apply,mul_div_assoc _ (Real.log n) (n:ℝ)]
  exact mul_div_mul_right _ _ hh

/-- For fixed k and T, the proportion of primes 11 modulo 12 giving a power
whose exponent has fewer than k divisors outside T tends to zero. -/
theorem exponent_divisors (k : ℕ) (T : Finset ℕ) :
    Tendsto (fun n : ℕ => (#(limited k T n):ℝ) / #(progression n)) atTop (𝓝 0) :=
  relative _ (limited_scale k T)

private theorem count_bound (j : ℕ) : #j.divisors ≤ 2^j.primeFactorsList.length := by
  by_cases hj : j = 0
  · simp [hj]
  rw [Nat.card_divisors hj, ← ArithmeticFunction.cardFactors_apply,
    ArithmeticFunction.cardFactors_eq_sum_factorization,Finsupp.sum,← prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  intro p _
  exact Nat.lt_two_pow_self

noncomputable def few_exponents (k n : ℕ) : Finset ℕ := by
  classical
  exact (progression n).filter (fun p => ∃ j : ℕ, a p = 4^j ∧ j.primeFactorsList.length ≤ k)

/-- Relative to all primes 11 modulo 12, those giving a power of four
whose exponent has at most k prime factors with multiplicity have density zero. -/
theorem simple_exponent_zero (k : ℕ) :
    Tendsto (fun n : ℕ => (#(few_exponents k n):ℝ) / #(progression n)) atTop (𝓝 0) := by
  classical
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (exponent_divisors (2^k+1) ∅) (fun _ => by positivity) ?_
  intro n
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hp,j,hj,hk⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp,j,hj,?_⟩
  simpa using (Nat.lt_succ_of_le ((count_bound j).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk)))

end PrimeSieve
