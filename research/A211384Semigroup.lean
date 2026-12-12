import A211384Sparse
import A211384Research

/-!
# A sparse family of prime-power terms of A211384

When a(n) is a power of two, each prime divisor p of n has a(p)=4^j.
Assume a fixed polynomial bound on the multiplier at p−1 for all such
divisors. The convergent prime sums of A211384Sparse then give a bounded
Euler product, even if the primes occur to arbitrary multiplicities.
The corresponding indices have convergent inverse t-power sums for every
t > 0. Their count up to N is little-o of N^ε for every ε > 0.
-/

namespace A211384Semigroup
open Finset Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open scoped Topology

private noncomputable def weight (t : ℝ) : ℕ →* ℝ where
  toFun n := (n:ℝ)^(-t)
  map_one' := by simp
  map_mul' n m := by
    rw [Nat.cast_mul]
    exact Real.mul_rpow (by positivity) (by positivity)

private theorem nonneg (t : ℝ) (n : ℕ) : 0 ≤ weight t n :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

private theorem sum_le {P : Set ℕ} {t : ℝ}
    (h : Summable (fun p : P => weight t p.val)) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p ∈ P) :
    ∑ p ∈ S, weight t p ≤ ∑' p : P, weight t p.val := by
  let i : (↑S : Set ℕ) → P := Set.inclusion (show (↑S : Set ℕ) ⊆ P from fun _ hp => hs _ hp)
  have hi : Function.Injective i := Set.inclusion_injective _
  have hz := h.sum_le_tsum (S.attach.image i) (fun p _ => nonneg t p.val)
  rw [sum_image hi.injOn] at hz
  rw [← sum_attach]
  exact hz

private theorem prod_le {P : Set ℕ} {t : ℝ} (ht : 0 < t)
    (h : Summable (fun p : P => weight t p.val)) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p ∈ P) (hp : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, (1-weight t p)⁻¹ ≤
      Real.exp ((1-weight t 2)⁻¹ * ∑' p : P, weight t p.val) := by
  have h₂ : weight t 2 < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hw : 0 < 1-weight t 2 := sub_pos.mpr h₂
  have hm := mul_le_mul_of_nonneg_left (sum_le h S hs) (inv_pos.mpr hw).le
  refine le_trans ?_ (Real.exp_le_exp.mpr hm)
  rw [mul_sum,Real.exp_sum]
  have hle (p : ℕ) (hp : p.Prime) : 1-weight t 2 ≤ 1-weight t p := by
    apply sub_le_sub_left
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le) (by linarith)
  refine prod_le_prod (fun p hm => (inv_pos.mpr (hw.trans_le (hle p (hp p hm)))).le) ?_
  intro p hm
  have h₁ := hle p (hp p hm)
  have hu := hw.trans_le h₁
  refine le_trans ?_ (Real.add_one_le_exp _)
  have hi := one_div_le_one_div_of_le hw h₁
  rw [one_div,one_div] at hi
  have he : (1-weight t p)⁻¹ = (1-weight t p)⁻¹ * weight t p + 1 := by
    have := inv_mul_cancel₀ hu.ne'
    rw [mul_sub,mul_one] at this
    linarith
  exact he.le.trans (add_le_add_left (mul_le_mul_of_nonneg_right hi (nonneg t p)) _)

/-- A convergent prime sum controls products with arbitrarily many
prime factors, including repetitions. -/
theorem closure {P T : Set ℕ} {t : ℝ} (ht : 0 < t)
    (h : Summable (fun p : P => (p.val:ℝ)^(-t)))
    (hn : ∀ n ∈ T, n ≠ 0)
    (hs : ∀ n ∈ T, ∀ p : ℕ, p.Prime → p ∣ n → p ∈ P) :
    Summable (fun n : T => (n.val:ℝ)^(-t)) := by
  classical
  change Summable (fun p : P => weight t p.val) at h
  change Summable (fun n : T => weight t n.val)
  refine summable_of_sum_le (c:=Real.exp ((1-weight t 2)⁻¹ *
    ∑' p : P, weight t p.val)) (fun n => nonneg t n.val) ?_
  intro U
  let S := U.biUnion (fun n => n.val.primeFactors)
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ∈ P := by
    obtain ⟨n,_,hpn⟩ := mem_biUnion.mp hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hpn
    exact ⟨hpr,hs n.val n.property p hpr hd⟩
  have hw {p : ℕ} (hp : p.Prime) : ‖weight t p‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (nonneg t p)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have he := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hw S).2
  rw [filter_true_of_mem (fun p hp => (hS p hp).1)] at he
  have hf (n : ℕ) (hn' : n ∈ U.image Subtype.val) : n ∈ Nat.factoredNumbers S := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn'
    have hx' := hn x.val x.property
    refine Nat.mem_factoredNumbers.mpr ⟨hx',?_⟩
    intro p hp
    obtain ⟨hpr,hd⟩ := (Nat.mem_primeFactorsList hx').mp hp
    exact mem_biUnion.mpr ⟨x,hx,Nat.mem_primeFactors.mpr ⟨hpr,hd,hx'⟩⟩
  have hb := sum_le he.summable _ hf
  rw [he.tsum_eq,sum_image Subtype.val_injective.injOn] at hb
  exact hb.trans (prod_le ht h S (fun p hp => (hS p hp).2) (fun p hp => (hS p hp).1))

/-- The cap is imposed on the prime divisors of n. Neither a bound
on the number of divisors nor a unit increment at n is required. -/
def family (C d : ℕ) : Set ℕ :=
  {n | 1 < n ∧ (∃ k : ℕ, a n = 2^k) ∧ ∀ p : ℕ, p.Prime → p ∣ n →
      a (p-1) ≤ C*p^d * a ((p-1)/2)}

theorem factors {C d n : ℕ} (hn : n ∈ family C d)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ A211384Sparse.polynomial C d := by
  obtain ⟨_,⟨k,hk⟩,hcap⟩ := hn
  have ho : ¬ 2 ∣ p := by
    intro ht
    have h₃ : 3 ∣ 2^k := by
      rw [← hk]
      exact (by decide : 3 ∣ a 2).trans (term_dvd (ht.trans hd))
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h₃)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hx : a p ∣ 2^k := by rw [← hk]; exact term_dvd hd
  obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
  obtain ⟨j,hj⟩ := A211384Research.power_two_exponent_even hp3 ho
    (OMA.A211384.prime_increment _ hp3 hp) he.symm
  exact ⟨hp,hp3,⟨j,by rw [he,hj,pow_mul]; rfl⟩,hcap p hp hd⟩

theorem summable (C d : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : family C d => (n.val:ℝ)^(-t)) :=
  closure ht (A211384Sparse.polynomial_summable C d ht)
    (fun _ h => by have := h.1; omega)
    (fun _ h _ hp hd => factors h hp hd)

open Classical in
noncomputable def count (C d N : ℕ) :=
  #((Icc 1 N).filter (fun n => n ∈ family C d))

private theorem count_bound (C d N : ℕ) {t : ℝ} (ht : 0 < t) :
    (count C d N : ℝ) * (N:ℝ)^(-t) ≤ ∑' n : family C d, (n.val:ℝ)^(-t) := by
  classical
  let S := (Icc 1 N).filter (fun n => n ∈ family C d)
  have hs (n : ℕ) (hn : n ∈ S) : n ∈ family C d := (mem_filter.mp hn).2
  have hf : Summable (fun n : family C d => weight t n.val) := summable C d ht
  refine le_trans ?_ (sum_le hf S hs)
  change (S.card:ℝ) * _ ≤ _
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro n hn
  obtain ⟨hn₀,hn₁⟩ := mem_Icc.mp (mem_filter.mp hn).1
  exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn₀) (by exact_mod_cast hn₁) (by linarith)

/-- The preceding Euler-product estimate bounds all indices, including
odd composite unit steps whose terms are even prime powers. -/
theorem subpower (C d : ℕ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun N : ℕ => (count C d N : ℝ) / (N:ℝ)^ε) atTop (𝓝 0) := by
  let B := ∑' n : family C d, (n.val:ℝ)^(-(ε/2))
  have ht : 0 < ε/2 := by linarith
  have hlim : Tendsto (fun N : ℕ => B * (N:ℝ)^(-(ε/2))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop ht).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h := mul_le_mul_of_nonneg_right (count_bound C d N ht)
    (by positivity : (0:ℝ) ≤ (N:ℝ)^(-(ε/2)))
  rw [mul_assoc,← Real.rpow_add (by positivity),show -(ε/2) + -(ε/2) = -ε by ring,
    Real.rpow_neg (by positivity),← div_eq_mul_inv] at h
  exact h

end A211384Semigroup
