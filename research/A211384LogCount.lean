import A211384Sieve
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Counting terms of A211384 that are powers of a fixed prime

The reciprocal prime density estimate of PrimeSieve and a finite Euler
product show that the sum of reciprocals of all qualifying indices
through N is at most (log N)^δ for every fixed δ > 0 and all sufficiently
large N. To estimate the unweighted count, expand log n as a divisor sum
of the von Mangoldt function and apply Chebyshev's upper bound.
-/

namespace A211384LogCount
open Filter Finset PrimeSieve
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open scoped Topology

private noncomputable def wt (s : ℝ) : ℕ →* ℝ where
  toFun n := ((n:ℝ)^s)⁻¹
  map_one' := by simp
  map_mul' n m := by
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),mul_inv]

private theorem nn (s : ℝ) (n : ℕ) : 0 ≤ wt s n := by
  change 0 ≤ ((n:ℝ)^s)⁻¹
  positivity

private theorem lt_one {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : p.Prime) : wt s p < 1 := by
  change ((p:ℝ)^s)⁻¹ < 1
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hp.one_lt) hs)

private theorem log_tends : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private noncomputable def z (n : ℕ) := 1 + (Real.log n)⁻¹

private theorem zeta : ∀ᶠ n : ℕ in atTop, ∑' i : ℕ, wt (z n) i ≤ 2 * Real.log n := by
  have hz : Tendsto z atTop (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := (tendsto_const_nhds (x:=(1:ℝ))).add log_tends.inv_tendsto_atTop
      rw [add_zero] at h
      exact h
    filter_upwards [log_tends.eventually (eventually_gt_atTop 0)] with n hn
    show 1 < 1 + (Real.log n)⁻¹
    exact lt_add_of_pos_right _ (inv_pos.mpr hn)
  have h := (tendsto_sub_mul_tsum_nat_rpow.comp hz).eventually
    (gt_mem_nhds (by norm_num : (1:ℝ) < 2))
  filter_upwards [h,log_tends.eventually (eventually_gt_atTop 0)] with n hn hl
  simp only [Function.comp_apply,one_div] at hn
  rw [show z n - 1 = (Real.log n)⁻¹ by unfold z; ring,inv_mul_lt_iff₀ hl] at hn
  rw [mul_comm]
  exact hn.le

private theorem prime_lower {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (hu : p ≤ n) :
    1/(p:ℝ)/3 ≤ wt (z n) p := by
  have hl := Real.log_pos (by exact_mod_cast hn : (1:ℝ) < n)
  have h₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hx : (p:ℝ)^((Real.log n)⁻¹) ≤ 3 := by
    apply le_trans _ (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9])
    rw [Real.rpow_def_of_pos h₀,Real.exp_le_exp,← div_eq_mul_inv]
    exact (div_le_one hl).mpr (Real.log_le_log h₀ (by exact_mod_cast hu))
  change 1/(p:ℝ)/3 ≤ ((p:ℝ)^(1+(Real.log n)⁻¹))⁻¹
  rw [show (1:ℝ)/p/3 = 1/(p*3) by ring, Real.rpow_add h₀,Real.rpow_one]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left hx h₀.le)

private theorem mertens : ∀ᶠ n : ℕ in atTop, harmonic (Pr n) ≤ 6 * Real.log (Real.log n) := by
  filter_upwards [zeta,eventually_gt_atTop 1,log_tends.eventually (eventually_ge_atTop 2)]
    with n hz hn hl
  have hs : 1 < z n := lt_add_of_pos_right _ (inv_pos.mpr (by linarith))
  have hf : Summable (fun i : ℕ => wt (z n) i) := Real.summable_nat_rpow_inv.mpr hs
  have hp (p : ℕ) (h : p ∈ Pr n) : p.Prime := (mem_filter.mp h).2
  have he := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers (f:=wt (z n)) hf (Pr n)
  rw [filter_true_of_mem hp] at he
  have hprod : Real.exp (harmonic (Pr n) / 3) ≤ ∏ p ∈ Pr n, (1-wt (z n) p)⁻¹ := by
    rw [PrimeSieve.harmonic,sum_div,Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) ?_
    intro p h
    have hw := sub_pos.mpr (lt_one (by linarith : 0 < z n) (hp p h))
    apply (Real.le_log_iff_exp_le (inv_pos.mpr hw)).mp
    rw [Real.log_inv]
    have hu := (mem_Ioc.mp (mem_filter.mp h).1).2
    linarith [Real.log_le_sub_one_of_pos hw,prime_lower hn (hp p h) hu]
  rw [he] at hprod
  have hl' : 0 < Real.log n := by linarith
  have h1 := (Real.le_log_iff_exp_le (by positivity : 0 < 2 * Real.log n)).mpr
    (hprod.trans ((Summable.tsum_subtype_le _ _ (nn _) hf).trans hz))
  rw [Real.log_mul (by norm_num) hl'.ne'] at h1
  linarith [Real.log_le_log (by norm_num) hl]

/-- Positive indices whose terms have a fixed prime base. The power
zero is allowed, so that the set contains 1 and is closed under divisors. -/
def only (r n : ℕ) : Prop := ∃ k : ℕ, a n = r^k

open Classical in
noncomputable def indices (r N : ℕ) : Finset ℕ := (Ioc 0 N).filter (only r)

private theorem mem_indices {r N n : ℕ} : n ∈ indices r N ↔ 0 < n ∧ n ≤ N ∧ only r n := by
  classical
  rw [indices,mem_filter,mem_Ioc]
  tauto

private theorem hereditary {r n d : ℕ} (hr : r.Prime) (h : only r n) (hd : d ∣ n) :
    only r d := by
  obtain ⟨k,he⟩ := h
  obtain ⟨e,_,he'⟩ := (Nat.dvd_prime_pow hr).mp
    (show a d ∣ r^k by rw [← he]; exact term_dvd hd)
  exact ⟨e,he'⟩

private theorem prime_mem {r N p : ℕ} (hp : p.Prime) (hN : p ≤ N) (h : only r p) :
    p ∈ insert 2 (E (HasFactor r) N) := by
  by_cases h₂ : p = 2
  · exact mem_insert.mpr (Or.inl h₂)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨k,hk⟩ := h
  have hk' : k ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hk
    have ha : p ≤ a p := PrimeSieve.increasing.id_le _
    omega
  exact mem_insert.mpr (Or.inr (mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨hp.pos,hN⟩,hp,hp3,by rw [hk]; exact dvd_pow_self _ hk'⟩))

private theorem geometric (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, (1-wt 1 p)⁻¹ ≤ Real.exp (2 * PrimeSieve.harmonic S) := by
  rw [PrimeSieve.harmonic,mul_sum,Real.exp_sum]
  have hw (p : ℕ) (hp : p.Prime) : 0 < 1-wt 1 p := sub_pos.mpr (lt_one (by norm_num) hp)
  refine Finset.prod_le_prod₀ (fun p h => (inv_pos.mpr (hw p (hp p h))).le) ?_
  intro p h
  have h₁ := hw p (hp p h)
  have h₂ : wt 1 p ≤ 1/2 := by
    change ((p:ℝ)^(1:ℝ))⁻¹ ≤ _
    rw [Real.rpow_one,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hp p h).two_le)
  have hi : (1-wt 1 p)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ h₁]
    linarith
  have hx := mul_le_mul_of_nonneg_right hi (nn 1 p)
  have he := inv_mul_cancel₀ h₁.ne'
  rw [mul_sub,mul_one] at he
  have h0 : 1/(p:ℝ) = wt 1 p := by change _ = ((p:ℝ)^(1:ℝ))⁻¹; rw [one_div,Real.rpow_one]
  rw [h0]
  exact le_trans (by linarith) (Real.add_one_le_exp _)

private theorem majorize {r : ℕ} (hr : r.Prime) (N : ℕ) :
    PrimeSieve.harmonic (indices r N) ≤
      Real.exp (2 * (1/2 + PrimeSieve.harmonic (E (HasFactor r) N))) := by
  let S := insert 2 (E (HasFactor r) N)
  have hp (p : ℕ) (h : p ∈ S) : p.Prime := by
    rcases mem_insert.mp h with rfl|h
    · decide
    · exact (mem_filter.mp h).2.1
  have hw {p : ℕ} (hp : p.Prime) : ‖wt 1 p‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (nn 1 p)]
    exact lt_one (by norm_num) hp
  have he := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hw S).2
  rw [filter_true_of_mem hp] at he
  have hsub : (↑(indices r N) : Set ℕ) ⊆ Nat.factoredNumbers S := by
    intro n hn
    obtain ⟨hn',hu,ha⟩ := mem_indices.mp hn
    refine Nat.mem_factoredNumbers.mpr ⟨hn'.ne',?_⟩
    intro p hp
    obtain ⟨hpr,hd⟩ := (Nat.mem_primeFactorsList hn'.ne').mp hp
    exact prime_mem hpr ((Nat.le_of_dvd hn' hd).trans hu) (hereditary hr ha hd)
  have hb := he.summable.sum_le_tsum ((indices r N).attach.image (Set.inclusion hsub))
    (fun m _ => nn 1 m.val)
  rw [he.tsum_eq,sum_image (Set.inclusion_injective hsub).injOn] at hb
  have hz : PrimeSieve.harmonic (indices r N) ≤ ∏ p ∈ S, (1-wt 1 p)⁻¹ := by
    rw [PrimeSieve.harmonic,← sum_attach]
    change (∑ x ∈ (indices r N).attach, (((x.val:ℝ)^(1:ℝ)))⁻¹) ≤ _ at hb
    simp only [Real.rpow_one] at hb
    simp only [one_div]
    exact hb
  have h₂ : 2 ∉ E (HasFactor r) N := by
    intro h
    have := (mem_filter.mp h).2.2.1
    omega
  refine hz.trans ((geometric S hp).trans ?_)
  unfold S
  rw [PrimeSieve.harmonic,sum_insert h₂,PrimeSieve.harmonic]
  norm_num

theorem harmonic_bound {r : ℕ} (hr : r.Prime) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, PrimeSieve.harmonic (indices r n) ≤ (Real.log n)^δ := by
  have hv := (divisor_density hr.one_lt).eventually (gt_mem_nhds (show 0 < δ/24 by positivity))
  have ht := Real.tendsto_log_atTop.comp log_tends
  filter_upwards [mertens,hv,eventually_ge_atTop 2,
    ht.eventually (eventually_ge_atTop (2/δ)),log_tends.eventually (eventually_gt_atTop 0)]
    with n hm hx hn ht' hl
  have hpos : 0 < PrimeSieve.harmonic (Pr n) := by
    refine sum_pos (fun p hp => ?_) ⟨2,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by decide,hn⟩,by decide⟩⟩
    have hp' := (mem_Ioc.mp (mem_filter.mp hp).1).1
    positivity
  have hx' := (div_lt_iff₀ hpos).mp hx
  have hh := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ δ/24)
  have ht'' := (div_le_iff₀ hδ).mp ht'
  refine (majorize hr n).trans ?_
  rw [Real.rpow_def_of_pos hl,Real.exp_le_exp]
  change 2 ≤ Real.log (Real.log n) * δ at ht''
  linarith

private theorem log_sum {r : ℕ} (hr : r.Prime) (N : ℕ) :
    ∑ n ∈ indices r N, Real.log n ≤
      2 * (Real.log 4 + 4) * N * PrimeSieve.harmonic (indices r N) := by
  let S := indices r N
  let T := S.sigma (fun n => n.divisors)
  let U := S.sigma (fun m => range (N/m+1))
  let F : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.2,x.1/x.2⟩
  let L : (Σ _ : ℕ, ℕ) → ℝ := fun x => ArithmeticFunction.vonMangoldt x.2
  have hm {x : Σ _ : ℕ, ℕ} (hx : x ∈ T) :
      x.1 ∈ S ∧ x.2 ∈ S ∧ x.2 ∣ x.1 := by
    obtain ⟨hs,hd⟩ := mem_sigma.mp hx
    obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp hd
    obtain ⟨hn,hu,hp⟩ := mem_indices.mp hs
    exact ⟨hs,mem_indices.mpr ⟨Nat.pos_of_dvd_of_pos hd hn,
      (Nat.le_of_dvd hn hd).trans hu,hereditary hr hp hd⟩,hd⟩
  have hsub : T.image F ⊆ U := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hn,hd,_⟩ := hm hx
    exact mem_sigma.mpr ⟨hd,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_indices.mp hn).2.1))⟩
  have hinj : Set.InjOn F ↑T := by
    intro x hx y hy hxy
    have he : x.2 = y.2 := congrArg Sigma.fst hxy
    have he' : x.1/x.2 = y.1/y.2 := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) hxy
    have hd := Nat.div_mul_cancel (hm hx).2.2
    rw [he',he,Nat.div_mul_cancel (hm hy).2.2] at hd
    exact Sigma.ext hd.symm (heq_of_eq he)
  have hsrc : (∑ n ∈ S, Real.log n) = ∑ x ∈ T.image F, L x := by
    rw [sum_image hinj]
    unfold T
    rw [sum_sigma]
    apply sum_congr rfl
    intro n _
    rw [← ArithmeticFunction.vonMangoldt_sum,← Nat.sum_div_divisors]
  have ht := sum_le_sum_of_subset_of_nonneg (f:=L) hsub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  rw [hsrc]
  refine ht.trans ?_
  unfold U
  rw [sum_sigma, PrimeSieve.harmonic,mul_sum]
  apply sum_le_sum
  intro m hm
  obtain ⟨hm₀,hmN,_⟩ := mem_indices.mp hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm₀
  have hle : (((N/m+1:ℕ):ℝ)) ≤ 2*((N:ℝ)/m) := by
    rw [Nat.cast_add,Nat.cast_one]
    have h₀ := Nat.cast_div_le (m:=N) (n:=m) (α:=ℝ)
    have h₁ : 1 ≤ (N:ℝ)/m := (one_le_div hm').mpr (by exact_mod_cast hmN)
    linarith
  refine (Chebyshev.sum_range_vonMangoldt_le _).trans ?_
  have hnn : 0 ≤ Real.log 4 + 4 := by positivity
  exact (mul_le_mul_of_nonneg_left hle hnn).trans (le_of_eq (by ring))

private theorem count_weighted {r : ℕ} (hr : r.Prime) (N : ℕ) :
    (#(indices r N):ℝ) * Real.log N ≤
      (2 * (Real.log 4 + 4)+1) * N * PrimeSieve.harmonic (indices r N) := by
  have h₁ : ∑ n ∈ indices r N, Real.log N ≤
      ∑ n ∈ indices r N, (Real.log n + (N:ℝ) * (1/(n:ℝ))) := by
    apply sum_le_sum
    intro n hn
    obtain ⟨hn,hu,_⟩ := mem_indices.mp hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    have hp' : 0 < (N:ℝ) := by exact_mod_cast hn.trans_le hu
    have hh := Real.log_le_sub_one_of_pos (div_pos hp' hp)
    rw [Real.log_div hp'.ne' hp.ne'] at hh
    rw [← mul_div_assoc,mul_one]
    linarith
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at h₁
  have h₂ := log_sum hr N
  unfold PrimeSieve.harmonic at h₂ ⊢
  linarith

/-- For each fixed prime r, the count of indices with a(n) a power of r
is o(N / (log N)^(1−ε)) for every ε > 0. -/
theorem frequency {r : ℕ} (hr : r.Prime) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun N : ℕ => (#(indices r N):ℝ) * (Real.log N)^(1-ε) / N) atTop (𝓝 0) := by
  let B := 2 * (Real.log 4+4)+1
  have hb : 0 ≤ B := by unfold B; positivity
  have ht : 0 < ε/2 := by linarith
  have hlim : Tendsto (fun N : ℕ => B * (Real.log N)^(-(ε/2))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop ht).comp log_tends).const_mul B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [log_tends.eventually (eventually_gt_atTop 0)] with N hN
    positivity
  filter_upwards [harmonic_bound hr ht,log_tends.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with N hH hl hN
  have hpos : (0:ℝ) < N := by exact_mod_cast hN
  have h₁ := (count_weighted hr N).trans (mul_le_mul_of_nonneg_left hH
    (by positivity : 0 ≤ B * N))
  have h₂ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (Real.log N)^(-ε))
  apply (div_le_iff₀ hpos).mpr
  calc
    _ = (#(indices r N):ℝ) * Real.log N * (Real.log N)^(-ε) := by
      rw [sub_eq_add_neg,Real.rpow_add hl,Real.rpow_one,mul_assoc]
    _ ≤ B*N*(Real.log N)^(ε/2)*(Real.log N)^(-ε) := by simpa only [Real.rpow_one,mul_assoc] using h₂
    _ = _ := by
      rw [mul_assoc (B*N),← Real.rpow_add hl,show ε/2 + -ε = -(ε/2) by ring]
      ring

/-- A fixed prime divisor of the index forces the prime base of the term,
so this applies to all prime-power terms at multiples of 3. -/
theorem multiples_three {N : ℕ} {n : ℕ} (hn : 0 < n) (hu : n ≤ N)
    (h3 : 3 ∣ n) (hp : IsPrimePow (a n)) : n ∈ indices 2 N := by
  obtain ⟨r,k,hr,_,he⟩ := (isPrimePow_nat_iff _).mp hp
  have h₂ : 2 ∣ r^k := by rw [he]; exact (by decide : 2 ∣ a 3).trans (term_dvd h3)
  have hr₂ := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp (Nat.prime_two.dvd_of_dvd_pow h₂)
  exact mem_indices.mpr ⟨hn,hu,k,by rw [hr₂,he]⟩

end A211384LogCount
