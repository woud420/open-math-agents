import A211384Single
import A211384Uniform

/-!
# A uniform upper bound for prime-power terms of A211384

Every index n > 1 whose term is a prime power has a prime factor p.
Once p is fixed, the prime base r is uniquely determined by a(p), and
a(n/p) is a power of r. For composite n choose the least prime factor.
The uniform fixed-base bound controls the count of n/p independently
of the base and summing over p costs at most a factor of log log N.
-/

namespace A211384AllPowers
open Finset Filter PrimeSieve
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open scoped Topology

private def base (p : ℕ) := (a p).minFac

def terms (N : ℕ) := (Ioc 0 N).filter (fun n => n = 1 ∨ IsPrimePow (a n))

private theorem mem_terms {n N : ℕ} :
    n ∈ terms N ↔ 0 < n ∧ n ≤ N ∧ (n = 1 ∨ IsPrimePow (a n)) := by
  rw [terms,mem_filter,mem_Ioc]
  tauto

private theorem hereditary {d n : ℕ} (hn : n = 1 ∨ IsPrimePow (a n)) (hd : d ∣ n)
    (h0 : 0 < d) : d = 1 ∨ IsPrimePow (a d) := by
  by_cases h : d = 1
  · exact Or.inl h
  have hd' : 1 < a d := lt_of_lt_of_le (by omega : 1 < d) (increasing.id_le d)
  rcases hn with rfl|hn
  · exact (h (Nat.eq_one_of_dvd_one hd)).elim
  obtain ⟨r,k,hr,hk,he⟩ := (isPrimePow_nat_iff _).mp hn
  obtain ⟨e,_,he'⟩ := (Nat.dvd_prime_pow hr).mp
    (show a d ∣ r^k by rw [he]; exact term_dvd hd)
  refine Or.inr ((isPrimePow_nat_iff _).mpr ⟨r,e,hr,?_,he'.symm⟩)
  by_contra! h
  rw [show e=0 by omega,pow_zero] at he'
  omega

private theorem prime_base {p : ℕ} (hp : p.Prime) : (base p).Prime :=
  Nat.minFac_prime (show a p ≠ 1 from ne_of_gt (hp.one_lt.trans_le (increasing.id_le _)))

private theorem factor {p n N : ℕ} (hn : n ∈ terms N) (hp : p.Prime) (hd : p ∣ n) :
    n/p ∈ A211384LogCount.indices (base p) N := by
  obtain ⟨hn0,hu,h⟩ := mem_terms.mp hn
  rcases h with h|h
  · rw [h] at hd
    exact (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  obtain ⟨r,k,hr,_,he⟩ := (isPrimePow_nat_iff _).mp h
  have hbase : base p = r := by
    apply (Nat.prime_dvd_prime_iff_eq (prime_base hp) hr).mp
    apply (prime_base hp).dvd_of_dvd_pow (n:=k)
    rw [he]
    exact (Nat.minFac_dvd _).trans (term_dvd hd)
  obtain ⟨e,_,he'⟩ := (Nat.dvd_prime_pow hr).mp
    (show a (n/p) ∣ r^k by rw [he]; exact term_dvd (Nat.div_dvd_of_dvd hd))
  classical
  rw [hbase,A211384LogCount.indices,mem_filter]
  exact ⟨mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 hd) hp.pos,
    (Nat.div_le_self ..).trans hu⟩,e,he'⟩

private theorem decompose (N : ℕ) :
    PrimeSieve.harmonic (terms N) ≤ 1 + ∑ p ∈ Pr N,
      (1/(p:ℝ)) * PrimeSieve.harmonic (A211384LogCount.indices (base p) N) := by
  let S := (Pr N).sigma (fun p => A211384LogCount.indices (base p) N)
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun z => z.1*z.2
  have sub : (terms N).erase 1 ⊆ S.image f := by
    intro n hn
    obtain ⟨hne,h⟩ := mem_erase.mp hn
    obtain ⟨h₀,h',_⟩ := mem_terms.mp h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
    have hm : p ∈ Pr N := mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hp.pos,(Nat.le_of_dvd h₀ hd).trans h'⟩,hp⟩
    exact mem_image.mpr ⟨⟨p,n/p⟩,mem_sigma.mpr ⟨hm,factor h hp hd⟩,Nat.mul_div_cancel' hd⟩
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => 1/(n:ℝ)) sub (by intros; positivity)
  have hi := sum_image_le_of_nonneg (s:=S) (g:=f) (f:=fun n : ℕ => 1/(n:ℝ)) (by intros; positivity)
  rw [show S = (Pr N).sigma (fun p => A211384LogCount.indices (base p) N) from rfl,sum_sigma] at hi
  have h1 : PrimeSieve.harmonic (terms N) ≤
      1 + ∑ n ∈ (terms N).erase 1, 1/(n:ℝ) := by
    by_cases h : 1 ∈ terms N
    · rw [PrimeSieve.harmonic,← add_sum_erase _ _ h]
      simp
    rw [erase_eq_of_notMem h,PrimeSieve.harmonic]
    linarith
  refine h1.trans (add_le_add_right ((hh.trans hi).trans ?_) _)
  apply sum_le_sum
  intro p _
  rw [PrimeSieve.harmonic,mul_sum]
  apply sum_le_sum
  intro m _
  exact le_of_eq (by simp [f,one_div,mul_comm])

private theorem log_tends : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem fixed_loglog :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, r.Prime →
      PrimeSieve.harmonic (A211384LogCount.indices r N) ≤ C * Real.log (Real.log N) := by
  obtain ⟨C,hC,h⟩ := A211384Strong.fixed
  refine ⟨7*C+1,by positivity,?_⟩
  filter_upwards [A211384LogCount.mertens,
    (Real.tendsto_log_atTop.comp log_tends).eventually (eventually_ge_atTop 1)] with N hm hl
  change 1 ≤ Real.log (Real.log N) at hl
  intro r hr
  refine (h _ _ hr).trans ?_
  have ht := mul_le_mul_of_nonneg_left hm hC
  linarith [mul_le_mul_of_nonneg_left hl hC]

theorem uniform_fixed {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, r.Prime →
      PrimeSieve.harmonic (A211384LogCount.indices r N) ≤ (Real.log N)^δ := by
  obtain ⟨C,hC,h⟩ := fixed_loglog
  have hlim := (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero.comp log_tends
  filter_upwards [h,log_tends.eventually (eventually_gt_atTop 0),
    hlim.eventually (gt_mem_nhds (show 0 < 1/C from by positivity))] with N hN hl hll
  change Real.log (Real.log N) / (Real.log N)^δ < 1/C at hll
  rw [div_lt_div_iff₀ (by positivity) hC,one_mul,mul_comm] at hll
  exact fun r hr => (hN r hr).trans hll.le

theorem loglog_square :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, PrimeSieve.harmonic (terms N) ≤
      C * Real.log (Real.log N)^2 := by
  obtain ⟨C,hC,h⟩ := fixed_loglog
  refine ⟨6*C+1,by positivity,?_⟩
  filter_upwards [A211384LogCount.mertens,h,
    (Real.tendsto_log_atTop.comp log_tends).eventually (eventually_ge_atTop 1)] with N hm hN hl
  let L := Real.log (Real.log N)
  change 1 ≤ L at hl
  refine (decompose N).trans ?_
  have hsum : ∑ p ∈ Pr N,
      1/(p:ℝ) * PrimeSieve.harmonic (A211384LogCount.indices (base p) N) ≤
      PrimeSieve.harmonic (Pr N) * (C*L) := by
    rw [PrimeSieve.harmonic,sum_mul]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
      (hN _ (prime_base (mem_filter.mp hp).2)) (by positivity)
  change PrimeSieve.harmonic (Pr N) ≤ 6 * L at hm
  change _ ≤ (6*C+1) * L^2
  nlinarith [mul_le_mul_of_nonneg_right hm (mul_nonneg hC.le (by linarith : 0 ≤ L))]

theorem harmonic_bound {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, PrimeSieve.harmonic (terms N) ≤ (Real.log N)^δ := by
  have h : 0 < δ/2 := by linarith
  have hlim := (isLittleO_log_rpow_atTop h).tendsto_div_nhds_zero.comp log_tends
  have hlim' := hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/12))
  filter_upwards [uniform_fixed h,A211384LogCount.mertens,
    log_tends.eventually (eventually_gt_atTop 0),hlim',
    ((tendsto_rpow_atTop h).comp log_tends).eventually (eventually_ge_atTop 2)]
    with N hN hm hl ht hu
  let T := (Real.log N)^(δ/2)
  have he : 2 ≤ T := hu
  have he' : 0 < T := by linarith
  have hs : Real.log (Real.log N) / T < 1/12 := ht
  have hh := (div_lt_iff₀ he').mp hs
  refine (decompose N).trans ?_
  have hsum : ∑ p ∈ Pr N,
      1/(p:ℝ) * PrimeSieve.harmonic (A211384LogCount.indices (base p) N) ≤
      PrimeSieve.harmonic (Pr N) * T := by
    rw [PrimeSieve.harmonic,sum_mul]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
      (hN _ (prime_base (mem_filter.mp hp).2)) (by positivity)
  have ht' : (Real.log N)^δ = T*T := by
    unfold T
    rw [← Real.rpow_add hl,show δ/2+δ/2 = δ by ring]
  rw [ht']
  nlinarith [mul_le_mul_of_nonneg_right (show PrimeSieve.harmonic (Pr N) ≤ T/2 by linarith) he'.le]

private theorem log_sum (N : ℕ) :
    ∑ n ∈ terms N, Real.log n ≤
      2 * (Real.log 4 + 4) * N * PrimeSieve.harmonic (terms N) := by
  let S := terms N
  let T := S.sigma (fun n => n.divisors)
  let U := S.sigma (fun m => range (N/m+1))
  let F : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.2,x.1/x.2⟩
  let L : (Σ _ : ℕ, ℕ) → ℝ := fun x => ArithmeticFunction.vonMangoldt x.2
  have hm {x : Σ _ : ℕ, ℕ} (hx : x ∈ T) :
      x.1 ∈ S ∧ x.2 ∈ S ∧ x.2 ∣ x.1 := by
    obtain ⟨hs,hd⟩ := mem_sigma.mp hx
    obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp hd
    obtain ⟨hn,hu,hp⟩ := mem_terms.mp hs
    exact ⟨hs,mem_terms.mpr ⟨Nat.pos_of_dvd_of_pos hd hn,
      (Nat.le_of_dvd hn hd).trans hu,hereditary hp hd (Nat.pos_of_dvd_of_pos hd hn)⟩,hd⟩
  have hsub : T.image F ⊆ U := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hn,hd,_⟩ := hm hx
    exact mem_sigma.mpr ⟨hd,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_terms.mp hn).2.1))⟩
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
  obtain ⟨hm₀,hmN,_⟩ := mem_terms.mp hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm₀
  have hle : (((N/m+1:ℕ):ℝ)) ≤ 2*((N:ℝ)/m) := by
    rw [Nat.cast_add,Nat.cast_one]
    have h₀ := Nat.cast_div_le (m:=N) (n:=m) (α:=ℝ)
    have h₁ : 1 ≤ (N:ℝ)/m := (one_le_div hm').mpr (by exact_mod_cast hmN)
    linarith
  refine (Chebyshev.sum_range_vonMangoldt_le _).trans ?_
  have hnn : 0 ≤ Real.log 4 + 4 := by positivity
  exact (mul_le_mul_of_nonneg_left hle hnn).trans (le_of_eq (by ring))

private theorem count_weighted (N : ℕ) :
    (#(terms N):ℝ) * Real.log N ≤
      (2 * (Real.log 4 + 4)+1) * N * PrimeSieve.harmonic (terms N) := by
  have h₁ : ∑ n ∈ terms N, Real.log N ≤
      ∑ n ∈ terms N, (Real.log n + (N:ℝ) * (1/(n:ℝ))) := by
    apply sum_le_sum
    intro n hn
    obtain ⟨hn,hu,_⟩ := mem_terms.mp hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    have hp' : 0 < (N:ℝ) := by exact_mod_cast hn.trans_le hu
    have hh := Real.log_le_sub_one_of_pos (div_pos hp' hp)
    rw [Real.log_div hp'.ne' hp.ne'] at hh
    rw [← mul_div_assoc,mul_one]
    linarith
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at h₁
  have h₂ := log_sum N
  unfold PrimeSieve.harmonic at h₂ ⊢
  linarith

private theorem card_le (N : ℕ) : #(PrimeSieve.powers N) ≤ #(terms N) := by
  have hs : (PrimeSieve.powers N).image (fun i => i+1) ⊆ terms N := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    exact mem_terms.mpr ⟨by omega,mem_range.mp hi,Or.inr hp⟩
  have hc := card_le_card hs
  rw [card_image_of_injective _ (by intro i j h; exact Nat.succ.inj h)] at hc
  exact hc

/-- Uniform over the prime base and without any condition on the step
or the multiplier. -/
theorem prime_power_count :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (#(PrimeSieve.powers N):ℝ) ≤ C * N * (Real.log (Real.log N))^2 / Real.log N := by
  obtain ⟨C,hC,h⟩ := loglog_square
  let B := 2 * (Real.log 4 + 4)+1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B*C,by positivity,?_⟩
  filter_upwards [h,log_tends.eventually (eventually_gt_atTop 0)] with N hN hl
  apply (le_div_iff₀ hl).mpr
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le N)) hl.le).trans
    ((count_weighted N).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ B*N)
  exact h₁.trans (le_of_eq (by ring))

/-- The count of positive indices whose terms are 1 or any prime power
is o(N / (log N)^(1−ε)) for every ε > 0. -/
theorem frequency {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun N : ℕ => (#(terms N):ℝ) * (Real.log N)^(1-ε) / N) atTop (𝓝 0) := by
  let B := 2 * (Real.log 4+4)+1
  have hb : 0 ≤ B := by unfold B; positivity
  have ht : 0 < ε/2 := by linarith
  have hlim : Tendsto (fun N : ℕ => B * (Real.log N)^(-(ε/2))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop ht).comp log_tends).const_mul B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [log_tends.eventually (eventually_gt_atTop 0)] with N hN
    positivity
  filter_upwards [harmonic_bound ht,log_tends.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with N hH hl hN
  have hpos : (0:ℝ) < N := by exact_mod_cast hN
  have h₁ := (count_weighted N).trans (mul_le_mul_of_nonneg_left hH
    (by positivity : 0 ≤ B * N))
  have h₂ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (Real.log N)^(-ε))
  apply (div_le_iff₀ hpos).mpr
  calc
    _ = (#(terms N):ℝ) * Real.log N * (Real.log N)^(-ε) := by
      rw [sub_eq_add_neg,Real.rpow_add hl,Real.rpow_one,mul_assoc]
    _ ≤ B*N*(Real.log N)^(ε/2)*(Real.log N)^(-ε) := by simpa only [Real.rpow_one,mul_assoc] using h₂
    _ = _ := by
      rw [mul_assoc (B*N),← Real.rpow_add hl,show ε/2 + -ε = -(ε/2) by ring]
      ring

/-- The number of prime-power terms through N, irrespective of the
prime base, grows strictly slower than N / (log N)^(1−ε) for every
ε > 0. -/
theorem prime_power_frequency {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun N : ℕ => (#(PrimeSieve.powers N):ℝ) * (Real.log N)^(1-ε) / N)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (frequency he) ?_ ?_
  · filter_upwards [log_tends.eventually (eventually_gt_atTop 0)] with N hN
    positivity
  filter_upwards [log_tends.eventually (eventually_gt_atTop 0)] with N hN
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le N)) (by positivity)) (by positivity)

private theorem composite_terms (N : ℕ) :
    #(terms N) ≤ 1 + #(Pr N) +
      ∑ p ∈ Pr N with p ≤ N/p, #(A211384LogCount.indices (base p) (N/p)) := by
  let S := ((Pr N).filter (fun p => p ≤ N/p)).sigma
    (fun p => A211384LogCount.indices (base p) (N/p))
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun z => z.1*z.2
  have hs : terms N ⊆ insert 1 (Pr N) ∪ S.image f := by
    intro n hn
    obtain ⟨hn0,hu,_⟩ := mem_terms.mp hn
    by_cases hne : n = 1
    · exact mem_union_left _ (mem_insert.mpr (Or.inl hne))
    by_cases hpr : n.Prime
    · exact mem_union_left _ (mem_insert.mpr (Or.inr
        (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn0,hu⟩,hpr⟩)))
    have hp := Nat.minFac_prime hne
    have hd := Nat.minFac_dvd n
    have hu' : n.minFac ≤ N/n.minFac :=
      (Nat.minFac_le_div hn0 hpr).trans (Nat.div_le_div_right hu)
    have hmem : n.minFac ∈ Pr N :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,(Nat.le_of_dvd hn0 hd).trans hu⟩,hp⟩
    refine mem_union_right _ (mem_image.mpr ⟨⟨n.minFac,n/n.minFac⟩,
      mem_sigma.mpr ⟨mem_filter.mpr ⟨hmem,hu'⟩,?_⟩,Nat.mul_div_cancel' hd⟩)
    classical
    have hm := factor hn hp hd
    rw [A211384LogCount.indices,mem_filter,mem_Ioc] at hm ⊢
    exact ⟨⟨hm.1.1,Nat.div_le_div_right hu⟩,hm.2⟩
  have h := (card_le_card hs).trans (card_union_le ..)
  have hu : #(insert 1 (Pr N)) ≤ #(Pr N) + 1 := card_insert_le ..
  have hh : #(S.image f) ≤ #S := card_image_le
  unfold S at hh h
  rw [card_sigma] at hh
  omega

private theorem term_count :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (#(terms N):ℝ)*Real.log N ≤ C*N*Real.log (Real.log N) := by
  obtain ⟨A,hA,ha⟩ := A211384Strong.prime_upper
  obtain ⟨B,hB,hb⟩ := A211384Strong.base_count
  refine ⟨1+A+18*B,by positivity,?_⟩
  filter_upwards [A211384LogCount.mertens,eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp log_tends).eventually (eventually_ge_atTop 1)]
    with N hm hN hll
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  change 1 ≤ Real.log (Real.log N) at hll
  let P := (Pr N).filter (fun p => p ≤ N/p)
  let f := fun p => #(A211384LogCount.indices (base p) (N/p))
  have hterm (p : ℕ) (h : p ∈ P) : (f p:ℝ) * Real.log N ≤ 3*B*N*(1/(p:ℝ)) := by
    obtain ⟨hm,hq⟩ := mem_filter.mp h
    have hpp := (mem_filter.mp hm).2
    let q := N/p
    have hq' : 2 ≤ q := hpp.two_le.trans hq
    have hl : N ≤ q^3 := by
      have h₁ : N < q*p+p := Nat.lt_div_mul_add hpp.pos
      have h₂ : q*p ≤ q*q := Nat.mul_le_mul_left _ hq
      have h₃ : q ≤ q*q := Nat.le_mul_of_pos_right _ (by omega)
      have h₄ : 2*(q*q) ≤ q*(q*q) := Nat.mul_le_mul_right _ hq'
      rw [pow_succ',sq]
      omega
    have hv := Real.log_le_log hp (by exact_mod_cast hl : (N:ℝ) ≤ (q:ℝ)^3)
    rw [Real.log_pow,Nat.cast_ofNat] at hv
    have hh := hb (base p) q (prime_base hpp)
    have hh' := hh.trans (mul_le_mul_of_nonneg_left (Nat.cast_div_le (α:=ℝ)) hB.le)
    refine (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) (f p))).trans ?_
    unfold f q at *
    linarith [show (3:ℝ)*B*N*(1/(p:ℝ)) = 3 * (B*(N/(p:ℝ))) by ring]
  have hsum := sum_le_sum hterm
  rw [← sum_mul,← mul_sum] at hsum
  have hmem : PrimeSieve.harmonic P ≤ PrimeSieve.harmonic (Pr N) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
  have hb' := hsum.trans (mul_le_mul_of_nonneg_left (hmem.trans hm)
    (by positivity : 0 ≤ 3 * B * N))
  have hc : (#(terms N):ℝ) ≤ 1 + #(Pr N) + ∑ p ∈ P, (f p:ℝ) := by
    exact_mod_cast composite_terms N
  refine (mul_le_mul_of_nonneg_right hc (Real.log_natCast_nonneg _)).trans ?_
  have hz := mul_le_mul_of_nonneg_left hll (by positivity : 0 ≤ (1+A)*N)
  linarith [ha N,Real.log_le_sub_one_of_pos hp]

/-- The count through N, allowing any prime base, is O(N log log N / log N). -/
theorem prime_power_single_log :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (#(PrimeSieve.powers N):ℝ) ≤ C*N*Real.log (Real.log N)/Real.log N := by
  obtain ⟨C,hC,h⟩ := term_count
  refine ⟨C,hC,?_⟩
  filter_upwards [h,log_tends.eventually (eventually_gt_atTop 0)] with N hN hl
  apply (le_div_iff₀ hl).mpr
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le N)) hl.le).trans hN

end A211384AllPowers
