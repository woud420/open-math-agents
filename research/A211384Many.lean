import A211384AllPowers

/-!
# Quantitative lower bounds for distinct prime factors of A211384

For a prime p use the least prime factor of a(p) as its label.
Every label of an index divides the corresponding term. For j new labels
there are at least j choices of prime to remove, so iterating this
procedure gives a factor of 1/j! in the reciprocal sum.
Once all labels are known the independent-prime sieve and a finite
Euler product bound the reciprocal sum of the remaining indices.
-/

namespace A211384Many
open Finset Filter PrimeSieve A211384Strong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open scoped Topology

private def label (p : ℕ) := (a p).minFac

private def labels (n : ℕ) := n.primeFactors.image label

private theorem prime_label {p : ℕ} (hp : p.Prime) : (label p).Prime :=
  Nat.minFac_prime (ne_of_gt (hp.one_lt.trans_le (increasing.id_le _)))

private theorem labels_mono {n d : ℕ} (hd : d ∣ n) (hn : 0 < n) : labels d ⊆ labels n :=
  image_subset_image (Nat.primeFactors_mono hd hn.ne')

private theorem labels_sub {n : ℕ} (hn : 0 < n) : labels n ⊆ (a n).primeFactors := by
  intro r hr
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨prime_label hp,(Nat.minFac_dvd _).trans (term_dvd hd),
    (hn.trans_le (increasing.id_le _)).ne'⟩

private def block (N k : ℕ) (T : Finset ℕ) :=
  (Ioc 0 N).filter (fun n => #(labels n \ T) ≤ k)

private theorem mem_block {n N k : ℕ} {T : Finset ℕ} :
    n ∈ block N k T ↔ 0 < n ∧ n ≤ N ∧ #(labels n \ T) ≤ k := by
  rw [block,mem_filter,mem_Ioc]
  tauto

private theorem all_seen :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (T : Finset ℕ), (∀ r ∈ T, r.Prime) →
      PrimeSieve.harmonic (block N 0 T) ≤
        Real.exp (1/2+2*K) * (C*(1+PrimeSieve.harmonic (Pr N)))^#T := by
  obtain ⟨C,hC,h⟩ := uniform_exp
  refine ⟨1+C,by linarith,?_⟩
  intro N T ht
  let P := fun r => E (HasFactor r) N
  let S := insert 2 (T.biUnion P)
  have hp (p : ℕ) (h : p ∈ S) : p.Prime := by
    rcases mem_insert.mp h with rfl|h
    · decide
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hr).2.1
  have hf (n : ℕ) (hn : n ∈ block N 0 T) :
      0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S := by
    obtain ⟨hn0,hu,hh⟩ := mem_block.mp hn
    have hs : labels n ⊆ T := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    refine ⟨hn0,?_⟩
    intro p hp hd
    by_cases h₂ : p = 2
    · exact mem_insert.mpr (Or.inl h₂)
    have hp' := hp.two_le
    exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨label p,
      hs (mem_image_of_mem label (Nat.mem_primeFactors.mpr ⟨hp,hd,hn0.ne'⟩)),
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,(Nat.le_of_dvd hn0 hd).trans hu⟩,
        hp,by omega,Nat.minFac_dvd _⟩⟩))
  have h₂ : 2 ∉ T.biUnion P := by
    intro h'
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp h'
    have := (mem_filter.mp hr).2.2.1
    omega
  have hsum : PrimeSieve.harmonic S ≤ 1/2 + ∑ r ∈ T, PrimeSieve.harmonic (P r) := by
    unfold S
    rw [PrimeSieve.harmonic,sum_insert h₂]
    push_cast
    apply add_le_add le_rfl
    let f : (Σ _ : ℕ, ℕ) → ℕ := fun z => z.2
    have he : T.biUnion P = (T.sigma P).image f := by
      ext n
      simp [f]
    rw [he]
    have h' := sum_image_le_of_nonneg (s:=T.sigma P) (g:=f)
      (f:=fun n : ℕ => 1/(n:ℝ)) (by intros; positivity)
    rw [sum_sigma] at h'
    exact h'
  have hh : 0 ≤ PrimeSieve.harmonic (Pr N) := sum_nonneg (by intros; positivity)
  refine (product_harm hp hf).trans ?_
  have hu : PrimeSieve.harmonic S + 2*K ≤ 1/2+2*K + ∑ r ∈ T, PrimeSieve.harmonic (P r) := by
    linarith
  refine (Real.exp_le_exp.mpr hu).trans ?_
  rw [Real.exp_add,Real.exp_sum,← prod_const]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) ?_) (by positivity)
  intro r hr
  exact (h _ (independent_factor (ht _ hr).one_lt) N).trans (by linarith)

private def exactly (N k : ℕ) (T : Finset ℕ) :=
  (Ioc 0 N).filter (fun n => #(labels n \ T) = k)

private theorem step (N k : ℕ) (T : Finset ℕ) :
    ((k+1:ℕ):ℝ) * PrimeSieve.harmonic (exactly N (k+1) T) ≤
      ∑ p ∈ Pr N, (1/(p:ℝ))*PrimeSieve.harmonic (exactly N k (insert (label p) T)) := by
  let S := (Pr N).sigma (fun p => exactly N k (insert (label p) T))
  let U := exactly N (k+1) T
  let R (n : ℕ) := n.primeFactors.filter (fun p => label p ∉ T)
  let W := U.sigma R
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun z => ⟨z.2,z.1/z.2⟩
  let g : (Σ _ : ℕ, ℕ) → ℝ := fun z => (1/(z.1:ℝ))*(1/(z.2:ℝ))
  have sub : W.image f ⊆ S := by
    intro z hz
    obtain ⟨⟨n,p⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hn,hp⟩ := mem_sigma.mp h
    obtain ⟨hn,hc⟩ := mem_filter.mp hn
    obtain ⟨h₀,h'⟩ := mem_Ioc.mp hn
    obtain ⟨hp,hnt⟩ := mem_filter.mp hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hm : p ∈ Pr N := mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hp.pos,(Nat.le_of_dvd h₀ hd).trans h'⟩,hp⟩
    have hdiv := Nat.div_pos (Nat.le_of_dvd h₀ hd) hp.pos
    have he : labels n = insert (label p) (labels (n/p)) := by
      have hx := Nat.primeFactors_mul hp.ne_zero hdiv.ne'
      rw [Nat.mul_div_cancel' hd,hp.primeFactors] at hx
      simp [labels,hx]
    have hh : labels (n/p) \ insert (label p) T = (labels n \ T).erase (label p) := by
      rw [he]
      ext x
      simp
      tauto
    have hm' : label p ∈ labels n \ T := mem_sdiff.mpr ⟨by rw [he]; simp,hnt⟩
    refine mem_sigma.mpr ⟨hm,mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨hdiv,(Nat.div_le_self ..).trans h'⟩,?_⟩⟩
    rw [hh,card_erase_of_mem hm',hc]
    omega
  have hd (z : Σ _ : ℕ, ℕ) (hz : z ∈ W) : z.2 ∣ z.1 :=
    Nat.dvd_of_mem_primeFactors (mem_filter.mp (mem_sigma.mp hz).2).1
  have hi : Set.InjOn f ↑W := by
    intro x hx y hy hxy
    have he : x.2 = y.2 := congrArg Sigma.fst hxy
    have he' : x.1/x.2 = y.1/y.2 := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) hxy
    have hu := Nat.div_mul_cancel (hd x hx)
    rw [he',he,Nat.div_mul_cancel (hd y hy)] at hu
    exact Sigma.ext hu.symm (heq_of_eq he)
  have hh := sum_le_sum_of_subset_of_nonneg (f:=g) sub (by unfold g; intros; positivity)
  rw [sum_image hi] at hh
  refine le_trans ?_ (le_trans hh ?_)
  · unfold W
    rw [sum_sigma,PrimeSieve.harmonic,mul_sum]
    apply sum_le_sum
    intro n hn
    have hsub : labels n \ T ⊆ (R n).image label := by
      intro r hr
      obtain ⟨hr,hnt⟩ := mem_sdiff.mp hr
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
      exact mem_image_of_mem label (mem_filter.mpr ⟨hp,hnt⟩)
    have hc : k+1 ≤ #(R n) := (mem_filter.mp hn).2.ge.trans
      ((card_le_card hsub).trans card_image_le)
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity : 0 ≤ 1/(n:ℝ))).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    have hdp := Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1
    unfold g f
    dsimp
    rw [one_div,one_div,one_div,← mul_inv,← Nat.cast_mul,Nat.mul_div_cancel' hdp]
  unfold S g
  rw [sum_sigma]
  simp only [PrimeSieve.harmonic,mul_sum]
  exact le_rfl

private theorem recursion_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N k : ℕ, ∀ Y : ℝ, 1 ≤ Y →
      PrimeSieve.harmonic (block N k ∅) ≤ Real.exp (1/2+2*K) * Y^k *
        Real.exp (C*(1+PrimeSieve.harmonic (Pr N))^2/Y) := by
  obtain ⟨C,hC,h⟩ := all_seen
  refine ⟨C,hC,?_⟩
  intro N k Y hY
  let D := Real.exp (1/2+2*K)
  let H := PrimeSieve.harmonic (Pr N)
  let B := C*(1+H)
  let L := C*(1+H)^2
  have hD : 0 < D := Real.exp_pos _
  have hH : 0 ≤ H := sum_nonneg (by intros; positivity)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC (by linarith)
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith))
  have hC' : 0 < C := by linarith
  have hn (j : ℕ) (T : Finset ℕ) (hT : ∀ r ∈ T, r.Prime) :
      PrimeSieve.harmonic (exactly N j T) ≤ D * B^#T * (L^j / (j.factorial:ℝ)) := by
    induction j generalizing T with
    | zero =>
      have hs : exactly N 0 T ⊆ block N 0 T := by simp [exactly,block]
      simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
      exact (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)).trans (h N T hT)
    | succ j ih =>
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (j+1:ℕ))
      have h₁ : ∑ p ∈ Pr N, (1/(p:ℝ))*PrimeSieve.harmonic (exactly N j (insert (label p) T)) ≤
          H * (D * B^(#T+1) * (L^j / (j.factorial:ℝ))) := by
        unfold H PrimeSieve.harmonic
        rw [sum_mul]
        apply sum_le_sum
        intro p hp
        have hx : ∀ r ∈ insert (label p) T, r.Prime := by
          intro r hr
          rcases mem_insert.mp hr with rfl|h₁
          · exact prime_label (mem_filter.mp hp).2
          · exact hT _ h₁
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (ih _ hx).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (card_insert_le ..)) hD.le)
          (by positivity))
      refine (step N j T).trans (h₁.trans ?_)
      rw [pow_succ B,pow_succ L,Nat.factorial_succ,Nat.cast_mul]
      have h₃ : H*B ≤ L := by unfold L B; nlinarith
      refine le_trans (le_of_eq (by ring))
        (le_trans (mul_le_mul_of_nonneg_left h₃
          (by positivity : 0 ≤ D * B^#T * (L^j/(j.factorial:ℝ)))) ?_)
      field_simp
      exact le_of_eq (by ring)
  let V := (range (k+1)).sigma (fun j => exactly N j ∅)
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun z => z.2
  have hs : block N k ∅ ⊆ V.image f := by
    intro n hn
    obtain ⟨hn,hk⟩ := mem_filter.mp hn
    exact mem_image.mpr ⟨⟨#(labels n \ ∅),n⟩,mem_sigma.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hk),mem_filter.mpr ⟨hn,rfl⟩⟩,rfl⟩
  have hi := sum_image_le_of_nonneg (s:=V) (g:=f) (f:=fun n : ℕ => 1/(n:ℝ)) (by intros; positivity)
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => 1/(n:ℝ)) hs (by intros; positivity)
  refine (hh.trans hi).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ L / Y) (k+1)) (by positivity))
  unfold V
  rw [sum_sigma,mul_sum]
  apply sum_le_sum
  intro j hj
  have h' : PrimeSieve.harmonic (exactly N j ∅) ≤ D*(L^j/(j.factorial:ℝ)) := by
    simpa using hn j ∅ (by simp)
  refine h'.trans ?_
  have hpos : 0 < Y := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hY (Nat.le_of_lt_succ (mem_range.mp hj))) hD.le) (by positivity))
  rw [div_pow]
  unfold D
  field_simp
  exact le_of_eq (by ring)

private theorem log_sum (N k : ℕ) :
    ∑ n ∈ block N k ∅, Real.log n ≤
      2 * (Real.log 4 + 4) * N * PrimeSieve.harmonic (block N k ∅) := by
  let S := block N k ∅
  let T := S.sigma (fun n => n.divisors)
  let U := S.sigma (fun m => range (N/m+1))
  let F : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.2,x.1/x.2⟩
  let L : (Σ _ : ℕ, ℕ) → ℝ := fun x => ArithmeticFunction.vonMangoldt x.2
  have hm {x : Σ _ : ℕ, ℕ} (hx : x ∈ T) :
      x.1 ∈ S ∧ x.2 ∈ S ∧ x.2 ∣ x.1 := by
    obtain ⟨hs,hd⟩ := mem_sigma.mp hx
    obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp hd
    obtain ⟨hn,hu,hp⟩ := mem_block.mp hs
    exact ⟨hs,mem_block.mpr ⟨Nat.pos_of_dvd_of_pos hd hn,
      (Nat.le_of_dvd hn hd).trans hu,(card_le_card (sdiff_subset_sdiff (labels_mono hd hn) (Subset.refl _))).trans hp⟩,hd⟩
  have hsub : T.image F ⊆ U := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hn,hd,_⟩ := hm hx
    exact mem_sigma.mpr ⟨hd,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_block.mp hn).2.1))⟩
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
  obtain ⟨hm₀,hmN,_⟩ := mem_block.mp hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm₀
  have hle : (((N/m+1:ℕ):ℝ)) ≤ 2*((N:ℝ)/m) := by
    rw [Nat.cast_add,Nat.cast_one]
    have h₀ := Nat.cast_div_le (m:=N) (n:=m) (α:=ℝ)
    have h₁ : 1 ≤ (N:ℝ)/m := (one_le_div hm').mpr (by exact_mod_cast hmN)
    linarith
  refine (Chebyshev.sum_range_vonMangoldt_le _).trans ?_
  have hnn : 0 ≤ Real.log 4 + 4 := by positivity
  exact (mul_le_mul_of_nonneg_left hle hnn).trans (le_of_eq (by ring))

private theorem count_weighted (N k : ℕ) :
    (#(block N k ∅):ℝ) * Real.log N ≤
      (2 * (Real.log 4 + 4)+1) * N * PrimeSieve.harmonic (block N k ∅) := by
  have h₁ : ∑ n ∈ block N k ∅, Real.log N ≤
      ∑ n ∈ block N k ∅, (Real.log n + (N:ℝ) * (1/(n:ℝ))) := by
    apply sum_le_sum
    intro n hn
    obtain ⟨hn,hu,_⟩ := mem_block.mp hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    have hp' : 0 < (N:ℝ) := by exact_mod_cast hn.trans_le hu
    have hh := Real.log_le_sub_one_of_pos (div_pos hp' hp)
    rw [Real.log_div hp'.ne' hp.ne'] at hh
    rw [← mul_div_assoc,mul_one]
    linarith
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at h₁
  have h₂ := log_sum N k
  unfold PrimeSieve.harmonic at h₂ ⊢
  linarith

private theorem few_card (N k : ℕ) : #(few (k+1) ∅ N) ≤ #(block N k ∅) := by
  have hs : (few (k+1) ∅ N).image (fun i => i+1) ⊆ block N k ∅ := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    refine mem_block.mpr ⟨by omega,mem_range.mp hi,?_⟩
    rw [sdiff_empty] at hp ⊢
    exact (card_le_card (labels_sub (by omega))).trans (Nat.le_of_lt_succ hp)
  have hc := card_le_card hs
  rw [card_image_of_injective _ (by intro i j h; exact Nat.succ.inj h)] at hc
  exact hc

/-- The constants and threshold are independent of k and N. Choosing Y of
order (log log N)^2 gives O_k(N (log log N)^(2k)/log N) for each fixed k.
Choosing Y of order log log N controls growing k. -/
theorem count :
    ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∀ (k : ℕ) (Y : ℝ), 1 ≤ Y →
      (#(few (k+1) ∅ N):ℝ)*Real.log N ≤ A*N*(Y^k*Real.exp (B*Real.log (Real.log N)^2/Y)) := by
  obtain ⟨C,hC,h⟩ := recursion_bound
  let D := 2*(Real.log 4 + 4)+1
  have hD : 0 < D := by unfold D; positivity
  let L := Real.exp (1/2+2*K)
  have hL : 0 < L := Real.exp_pos _
  have hC' : 0 < C := by linarith
  refine ⟨1+D*L,C*49,by linarith [mul_nonneg hD.le hL.le],by linarith,?_⟩
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [A211384LogCount.mertens,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)] with N hm hl
  change 1 ≤ Real.log (Real.log N) at hl
  intro k Y hY
  have hH : 0 ≤ PrimeSieve.harmonic (Pr N) := sum_nonneg (by intros; positivity)
  have hh : 1+PrimeSieve.harmonic (Pr N) ≤ 7*Real.log (Real.log N) := by linarith
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) hC'.le
  rw [mul_pow,← mul_assoc,show (7:ℝ)^2=49 by norm_num] at hu
  have hs := (h N k Y hY).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ Y))) (by positivity))
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (few_card N k)) (Real.log_natCast_nonneg _)).trans
    ((count_weighted N k).trans ?_)
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ D*N)).trans ?_
  change D * N * (L * Y^k * _) ≤ _
  rw [mul_assoc L,← mul_assoc,mul_right_comm D (N:ℝ) L]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (by positivity)

/-- Number of distinct prime factors demanded up to endpoint N. -/
noncomputable def cutoff (c : ℝ) (N : ℕ) :=
  ⌊c * Real.log (Real.log N) / Real.log (Real.log (Real.log N))⌋₊

private theorem log_tends : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem growing_bound {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ N : ℕ in atTop,
      (#(few (cutoff c N+1) ∅ N):ℝ)/N ≤ A*(Real.log N)^(-((1-c)/4)) := by
  obtain ⟨A,B,hA,hB,h⟩ := count
  have hD : 0 < (1-c)/4 := by linarith
  have hA' : 0 < A := by linarith
  have hB' : 0 < B := by linarith
  let d := (1-c)/4
  let U := (1+B/d)
  have hd : 0 < d := hD
  have hu : 1 ≤ U := by unfold U; exact le_add_of_nonneg_right (by positivity)
  have hu' : 0 < U := by linarith
  have ht := Real.tendsto_log_atTop.comp log_tends
  have ht' := Real.tendsto_log_atTop.comp ht
  refine ⟨A,hA,?_⟩
  filter_upwards [h,eventually_gt_atTop 0,log_tends.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop 1),ht'.eventually (eventually_gt_atTop 0),
    ht'.eventually (eventually_ge_atTop (c*Real.log U/d))] with N hN h₀ h₁ h₂ h₃ h₄
  let L := Real.log (Real.log N)
  let M := Real.log L
  let k := cutoff c N
  change 1 ≤ L at h₂
  have hL : 0 < L := by linarith
  change 0 < M at h₃
  change c*Real.log U/d ≤ M at h₄
  have h₅ : (k:ℝ)*M ≤ c*L :=
    (le_div_iff₀ h₃).mp (Nat.floor_le (by positivity : 0 ≤ c*L/M))
  have h₆ : (k:ℝ)*Real.log U ≤ d*L := by
    apply le_of_mul_le_mul_left _ hc
    have hx := (div_le_iff₀ hd).mp h₄
    linarith [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_left h₅ hd.le]
  have hz : B*L^2/(U*L) ≤ d*L := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hh : B ≤ d*U := by unfold U; field_simp; nlinarith
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg L)).trans (le_of_eq (by ring))
  have hx : (U*L)^k * Real.exp (B*L^2/(U*L)) ≤ (Real.log N)^(-d+1) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow,
      Real.log_mul hu'.ne' hL.ne',Real.log_rpow h₁]
    change (k:ℝ)*(Real.log U+M)+_ ≤ (-d+1)*L
    have he : 4*d = 1-c := by unfold d; ring
    linarith [congrArg (fun x : ℝ => x*L) he,mul_nonneg hd.le hL.le]
  have hcount : (#(few (k+1) ∅ N):ℝ)*Real.log N ≤ A*N*(Real.log N)^(-d+1) :=
    (hN k (U*L) (one_le_mul_of_one_le_of_one_le hu h₂)).trans
      (mul_le_mul_of_nonneg_left hx (by positivity))
  apply (div_le_iff₀ (by exact_mod_cast h₀ : 0 < (N:ℝ))).mpr
  apply le_of_mul_le_mul_right _ h₁
  refine hcount.trans (le_of_eq ?_)
  rw [Real.rpow_add h₁,Real.rpow_one]
  unfold d
  ring

/-- For any fixed 0 < c < 1, almost every n ≤ N has more than
c log log N / log log log N distinct prime factors in its term. -/
theorem growing {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    Tendsto (fun N : ℕ => (#(few (cutoff c N+1) ∅ N):ℝ)/N) atTop (𝓝 0) := by
  obtain ⟨A,_,h⟩ := growing_bound hc hc'
  have hlim : Tendsto (fun N : ℕ => A * (Real.log N)^(-((1-c)/4))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < (1-c)/4)).comp log_tends).const_mul A
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ => by positivity)) h

end A211384Many
