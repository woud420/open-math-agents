import A211384Strong

/-!
# Uniform counting for a single prime base

Weight an index by its logarithm, split its Mangoldt divisor sum at
the 64th root of the endpoint, and bound the small divisors by strong
induction. For the large divisors, the loss in the Euler product for
the cofactor cancels the gain in the independent-prime sieve.
-/

namespace A211384Strong
open Finset Filter PrimeSieve A211384LogCount
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open scoped Topology

private theorem mem_indices {r N n : ℕ} : n ∈ indices r N ↔ 0 < n ∧ n ≤ N ∧ only r n := by
  classical
  rw [indices,mem_filter,mem_Ioc]
  tauto

private noncomputable def boost (r N : ℕ) := Real.exp (PrimeSieve.harmonic (E (HasFactor r) N))

private theorem boost_pos (r N : ℕ) : 0 < boost r N := Real.exp_pos _

private theorem abel_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r N : ℕ, r.Prime → 0 < N → boost r N ≤ C * Real.sqrt N := by
  obtain ⟨C,hC,h⟩ := uniform_exp
  refine ⟨1+2*C,by positivity,?_⟩
  intro r N hr hN
  have hk (k : ℕ) : PrimeSieve.harmonic (Ioc 0 k) ≤ 2 * Real.sqrt k := by
    induction k with
    | zero => simp [PrimeSieve.harmonic]
    | succ k ih =>
      have h₀ : (0:ℝ) < (k+1:ℕ) := by positivity
      have h₁ := Real.sqrt_pos.mpr h₀
      have hd : 1/(↑(k+1:ℕ):ℝ) ≤ 2 * Real.sqrt (k+1:ℕ) - 2 * Real.sqrt k := by
        have ht : 1 ≤ Real.sqrt (k+1:ℕ) := Real.one_le_sqrt.mpr (by push_cast; linarith)
        have hx := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k)
        have hy := Real.sq_sqrt h₀.le
        have ha : 1 ≤ (2 * Real.sqrt (k+1:ℕ) - 2 * Real.sqrt k) * Real.sqrt (k+1:ℕ) := by
          push_cast at *
          nlinarith [sq_nonneg (Real.sqrt (↑k+1) - Real.sqrt k)]
        apply (div_le_iff₀ h₀).mpr
        have hmul := one_le_mul_of_one_le_of_one_le ha ht
        rw [mul_assoc,← sq,hy] at hmul
        exact hmul
      have he : Ioc 0 (k+1) = insert (k+1) (Ioc 0 k) := by ext x; simp; omega
      rw [he,PrimeSieve.harmonic,sum_insert (by simp)]
      unfold PrimeSieve.harmonic at ih
      linarith
  have hc : PrimeSieve.harmonic (Pr N) ≤ PrimeSieve.harmonic (Ioc 0 N) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
  have hy : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  refine (h _ (independent_factor hr.one_lt) N).trans ?_
  linarith [mul_le_mul_of_nonneg_left (hc.trans (hk N)) hC]

theorem prime_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, (#(Pr N):ℝ)*Real.log N ≤ C*N := by
  have hp := pnt.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hp.and (eventually_gt_atTop 0))
  refine ⟨2+Real.log A,by positivity,?_⟩
  intro N
  by_cases hN : A ≤ N
  · obtain ⟨hh,hN'⟩ := hA N hN
    have hh' := (div_lt_iff₀ (by exact_mod_cast hN' : (0:ℝ) < N)).mp
      (show (#(Pr N):ℝ)*Real.log N/N < 2 from hh)
    linarith [mul_nonneg (Real.log_natCast_nonneg A) (Nat.cast_nonneg (α:=ℝ) N)]
  by_cases hN' : N = 0
  · simp [hN']
  have hb : (#(Pr N):ℝ) ≤ N := by
    exact_mod_cast (show #(Pr N) ≤ N by simpa [Pr] using card_filter_le (Ioc 0 N) Nat.Prime)
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < N) (by exact_mod_cast not_le.mp hN |>.le : (N:ℝ) ≤ A)
  rw [mul_comm _ (N:ℝ)]
  exact mul_le_mul hb (by linarith) (Real.log_natCast_nonneg _) (by positivity)

private theorem weighted :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r N : ℕ, r.Prime → 2 ≤ N →
      (∑ d ∈ indices r N, ArithmeticFunction.vonMangoldt d) * boost r N ≤ C*N := by
  obtain ⟨C,hC,h⟩ := uniform_count
  obtain ⟨A,hA,ha⟩ := prime_upper
  obtain ⟨B,hB,hb⟩ := abel_upper
  obtain ⟨D,hd⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let L := |D| + Real.log 2
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨C*A + L*B,by positivity,?_⟩
  intro r N hr hN
  let E' := E (HasFactor r) N
  let R := (Ioc 0 N).filter (fun n => ¬ n.Prime)
  let Λ := ArithmeticFunction.vonMangoldt
  have hsub : indices r N ⊆ (insert 2 E') ∪ R := by
    intro d h
    obtain ⟨hd,hu,hq⟩ := mem_indices.mp h
    by_cases hp : d.Prime
    · exact mem_union_left _ (prime_mem hp hu hq)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hd,hu⟩,hp⟩)
  have ht := sum_le_sum_of_subset_of_nonneg (f:=fun n => Λ n) hsub
    (by intros; exact ArithmeticFunction.vonMangoldt_nonneg)
  have hp : (∑ d ∈ insert 2 E', Λ d) ≤ Real.log 2 + (#E':ℝ) * Real.log N := by
    have hne : 2 ∉ E' := by intro ht; have := (mem_filter.mp ht).2.2.1; omega
    rw [sum_insert hne,← nsmul_eq_mul,← sum_const]
    apply add_le_add
    · exact le_of_eq (by simpa [Λ] using ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two)
    apply sum_le_sum
    intro d hh
    obtain ⟨hm,hp⟩ := mem_filter.mp hh
    rw [show Λ d = Real.log d from ArithmeticFunction.vonMangoldt_apply_prime hp.1]
    exact Real.log_le_log (by exact_mod_cast hp.1.pos) (by exact_mod_cast (mem_Ioc.mp hm).2)
  have hr' : (∑ d ∈ R, Λ d) ≤ |D| * Real.sqrt N := by
    have hh := hd N
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hdis : Disjoint (insert 2 E') R := by
    apply disjoint_left.mpr
    intro d hd hR
    apply (mem_filter.mp hR).2
    rcases mem_insert.mp hd with rfl|hd
    · exact Nat.prime_two
    · exact (mem_filter.mp hd).2.1
  rw [sum_union hdis] at ht
  have hb' : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N))
  have hy : ∑ d ∈ indices r N, Λ d ≤ (#E':ℝ) * Real.log N + L*Real.sqrt N := by
    unfold L
    linarith [mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ Real.log 2)]
  change (∑ d ∈ indices r N, Λ d) * boost r N ≤ _
  refine (mul_le_mul_of_nonneg_right hy (boost_pos r N).le).trans ?_
  have h₁ : (#E':ℝ)*boost r N ≤ C*#(Pr N) := h _ (independent_factor hr.one_lt) N
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.log_natCast_nonneg N)
  have h₃ := mul_le_mul_of_nonneg_left (ha N) hC
  have h₄ := mul_le_mul_of_nonneg_left (hb r N hr (by omega)) (mul_nonneg hL (Real.sqrt_nonneg N))
  have h₅ : L*Real.sqrt N*(B*Real.sqrt N) = L*B*N := by
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (by positivity)]
  linarith

private theorem mangoldt_log (Y : ℕ) (hY : 0 < Y) :
    ∑ p ∈ Ioc 0 Y, ArithmeticFunction.vonMangoldt p / (p:ℝ) ≤ 2 * Real.log Y := by
  let S := (Ioc 0 Y).sigma (fun p => Ioc 0 (Y/p))
  let T := (Ioc 0 Y).sigma (fun n => n.divisors)
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun z => ⟨z.1*z.2,z.1⟩
  let g : (Σ _ : ℕ, ℕ) → ℝ := fun z => ArithmeticFunction.vonMangoldt z.2
  have hs : S.image f ⊆ T := by
    intro z hz
    obtain ⟨⟨p,m⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hm⟩ := mem_sigma.mp h
    have hp0 := (mem_Ioc.mp hp).1
    obtain ⟨hm0,hmy⟩ := mem_Ioc.mp hm
    have hpm := Nat.mul_pos hp0 hm0
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hpm,
      (Nat.mul_le_mul_left p hmy).trans (Nat.mul_div_le ..)⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right ..,hpm.ne'⟩⟩
  have hi : Set.InjOn f ↑S := by
    rintro ⟨p,m⟩ h ⟨q,n⟩ _ he
    have h₁ : p = q := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
    subst q
    have h₂ : p*m = p*n := congrArg Sigma.fst he
    have hp := (mem_Ioc.mp (mem_sigma.mp h).1).1
    rw [Nat.eq_of_mul_eq_mul_left hp h₂]
  have ht := sum_le_sum_of_subset_of_nonneg (f:=g) hs
    (by intros; exact ArithmeticFunction.vonMangoldt_nonneg)
  rw [sum_image hi] at ht
  have hx : ∑ z ∈ T, g z ≤ (Y:ℝ) * Real.log Y := by
    unfold T g
    rw [sum_sigma]
    refine le_trans (sum_le_card_nsmul _ _ (Real.log Y) ?_) ?_
    · intro n hn
      obtain ⟨hn,hn'⟩ := mem_Ioc.mp hn
      rw [ArithmeticFunction.vonMangoldt_sum]
      exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hn')
    simp [nsmul_eq_mul]
  have hsrc : ∑ z ∈ S, g (f z) = ∑ p ∈ Ioc 0 Y, ((Y/p:ℕ):ℝ) * ArithmeticFunction.vonMangoldt p := by
    unfold S f g
    rw [sum_sigma]
    apply sum_congr rfl
    intro p _
    simp [nsmul_eq_mul]
  rw [hsrc] at ht
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hY : (0:ℝ) < Y)
  rw [mul_sum]
  have hbound (p : ℕ) (h : p ∈ Ioc 0 Y) :
      Y * (ArithmeticFunction.vonMangoldt p / (p:ℝ)) ≤ 2 * (((Y/p:ℕ):ℝ) * ArithmeticFunction.vonMangoldt p) := by
    have hp := (mem_Ioc.mp h).1
    have hu := (mem_Ioc.mp h).2
    have hle : (Y:ℝ) / p ≤ 2 * ((Y/p:ℕ):ℝ) := by
      apply (div_le_iff₀ (by exact_mod_cast hp : (0:ℝ) < p)).mpr
      have h₁ := Nat.lt_div_mul_add (a:=Y) hp
      have h₂ := Nat.mul_le_mul_right p ((Nat.one_le_div_iff hp).mpr hu)
      rw [one_mul] at h₂
      exact_mod_cast (by rw [mul_assoc]; omega : Y ≤ 2 * (Y/p) * p)
    rw [← mul_div_assoc,mul_comm (Y:ℝ),mul_div_assoc,mul_comm (ArithmeticFunction.vonMangoldt p),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle (ArithmeticFunction.vonMangoldt_nonneg)
  refine (sum_le_sum hbound).trans ?_
  rw [← mul_sum]
  linarith

private theorem boost_gap :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r N Y : ℕ, r.Prime → Y^64 ≤ N → N < (Y+1)^64 →
      boost r N ≤ A*boost r Y := by
  obtain ⟨M,hm,hgap⟩ := gap_uniform
  refine ⟨Real.exp M,by positivity,?_⟩
  intro r N Y hr hy hy'
  let F := HasFactor r
  have hf : Independent F := independent_factor hr.one_lt
  have hs : PrimeSieve.harmonic (E F N) ≤ PrimeSieve.harmonic (E F Y) + M := by
    have hyN := (Nat.le_self_pow (by decide : 64 ≠ 0) Y).trans hy
    have hsub : E F Y ⊆ E F N := filter_subset_filter _ (Ioc_subset_Ioc_right hyN)
    have hpr : Pr Y ⊆ Pr ((Y+1)^64) := filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
    have hdiff : E F N \ E F Y ⊆ Pr ((Y+1)^64) \ Pr Y := by
      intro p h
      obtain ⟨hx,hn⟩ := mem_sdiff.mp h
      obtain ⟨hu,hf'⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨Ioc_subset_Ioc_right hy'.le hu,hf.prime hf'⟩,
        fun hp => hn (mem_filter.mpr ⟨(mem_filter.mp hp).1,hf'⟩)⟩
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℝ)) hdiff (by intros; positivity)
    have hg := hgap Y
    unfold PrimeSieve.harmonic at hg ⊢
    rw [← sum_sdiff hsub]
    rw [← sum_sdiff hpr] at hg
    linarith
  have he := Real.exp_le_exp.mpr hs
  rw [Real.exp_add,mul_comm] at he
  exact he

private theorem boost_harm (r N : ℕ) (hr : r.Prime) :
    PrimeSieve.harmonic (indices r N) ≤ Real.exp (1/2 + 2*K) * boost r N := by
  let S := insert 2 (E (HasFactor r) N)
  have hp (p : ℕ) (h : p ∈ S) : p.Prime := by
    rcases mem_insert.mp h with rfl|h
    · decide
    · exact (mem_filter.mp h).2.1
  have hf (n : ℕ) (hn : n ∈ indices r N) :
      0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S := by
    classical
    obtain ⟨ht,he⟩ := mem_filter.mp hn
    obtain ⟨hn',hu⟩ := mem_Ioc.mp ht
    exact ⟨hn',fun p hp hd => prime_mem hp ((Nat.le_of_dvd hn' hd).trans hu) (hereditary hr he hd)⟩
  have h₂ : 2 ∉ E (HasFactor r) N := by
    intro ht
    have := (mem_filter.mp ht).2.2.1
    omega
  refine (product_harm hp hf).trans ?_
  have hh : PrimeSieve.harmonic S + 2*K =
      1/2 + 2*K + PrimeSieve.harmonic (E (HasFactor r) N) := by
    unfold S
    rw [PrimeSieve.harmonic,sum_insert h₂,PrimeSieve.harmonic]
    norm_num
    ring
  rw [hh,Real.exp_add]
  exact le_rfl

private theorem log_error (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (Real.log N - Real.log n) ≤ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have he : Ioc 0 (N+1) = insert (N+1) (Ioc 0 N) := by ext x; simp; omega
    rw [he,sum_insert (by simp),sub_self,zero_add]
    by_cases h : N = 0
    · simp [h]
    have h₀ : (0:ℝ) < N := by positivity
    have h₁ : (0:ℝ) < (N+1:ℕ) := by positivity
    have hh := Real.log_le_sub_one_of_pos (div_pos h₁ h₀)
    rw [Real.log_div h₁.ne' h₀.ne',le_sub_iff_add_le,le_div_iff₀ h₀] at hh
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero] at ih ⊢
    linarith

private theorem log_weight {r N Y : ℕ} (hr : r.Prime) :
    (#(indices r N):ℝ) * Real.log N ≤ N +
      (∑ d ∈ Ioc 0 Y, (#(indices r (N/d)):ℝ)*ArithmeticFunction.vonMangoldt d) +
      ∑ m ∈ indices r N with Y < N/m,
        ∑ d ∈ indices r (N/m), ArithmeticFunction.vonMangoldt d := by
  let S := indices r N
  let T := S.sigma (fun n => n.divisors)
  let U := (Ioc 0 Y).sigma (fun d => indices r (N/d))
  let V := (S.filter (fun m => Y < N/m)).sigma (fun m => indices r (N/m))
  let F : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun z => ⟨z.2,z.1/z.2⟩
  let G : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun z => ⟨z.1/z.2,z.2⟩
  let Λ := ArithmeticFunction.vonMangoldt
  have hm (z : Σ _ : ℕ, ℕ) (hz : z ∈ T) :
      0 < z.2 ∧ z.1/z.2 ∈ S ∧ z.2 ∣ z.1 ∧ z.1/z.2 ∈ indices r (N/z.2) ∧
      z.2 ∈ indices r (N/(z.1/z.2)) := by
    obtain ⟨hn,hd⟩ := mem_sigma.mp hz
    obtain ⟨hn0,hu,hq⟩ := mem_indices.mp hn
    obtain ⟨hd,_⟩ := Nat.mem_divisors.mp hd
    have hd0 := Nat.pos_of_dvd_of_pos hd hn0
    have hdiv := Nat.div_pos (Nat.le_of_dvd hn0 hd) hd0
    have hdq := hereditary hr hq (Nat.div_dvd_of_dvd hd)
    exact ⟨hd0,mem_indices.mpr ⟨hdiv,(Nat.div_le_self ..).trans hu,hdq⟩,hd,
      mem_indices.mpr ⟨hdiv,Nat.div_le_div_right hu,hdq⟩,
      mem_indices.mpr ⟨hd0,(Nat.le_div_iff_mul_le hdiv).mpr (by rwa [Nat.mul_div_cancel' hd]),
        hereditary hr hq hd⟩⟩
  have hinj (z w : Σ _ : ℕ, ℕ) (hz : z ∈ T) (hw : w ∈ T)
      (h₁ : z.2 = w.2) (h₂ : z.1/z.2 = w.1/w.2) : z = w := by
    have hd := Nat.div_mul_cancel (hm _ hz).2.2.1
    rw [h₂,h₁,Nat.div_mul_cancel (hm _ hw).2.2.1] at hd
    exact Sigma.ext hd.symm (heq_of_eq h₁)
  let P (z : Σ _ : ℕ, ℕ) := z.2 ≤ Y
  have hsmall : ∑ z ∈ T with P z, Λ z.2 ≤ ∑ z ∈ U, Λ z.1 := by
    have hi : Set.InjOn F ↑(T.filter P) := fun z hz w hw h =>
      hinj z w (mem_filter.mp hz).1 (mem_filter.mp hw).1 (congrArg Sigma.fst h)
        (congrArg (fun z : Σ _ : ℕ, ℕ => z.2) h)
    have hs : (T.filter P).image F ⊆ U := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨hz,h⟩ := mem_filter.mp hz
      obtain ⟨hd,_,_,hm,_⟩ := hm z hz
      exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hd,h⟩,hm⟩
    have ht := sum_le_sum_of_subset_of_nonneg (f:=fun z => Λ z.1) hs
      (by intros; exact ArithmeticFunction.vonMangoldt_nonneg)
    rw [sum_image hi] at ht
    exact ht
  have hlarge : ∑ z ∈ T with ¬ P z, Λ z.2 ≤ ∑ z ∈ V, Λ z.2 := by
    have hi : Set.InjOn G ↑(T.filter (fun z => ¬ P z)) := by
      intro z hz w hw h
      have hh := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) h
      exact hinj z w (mem_filter.mp hz).1 (mem_filter.mp hw).1 hh (congrArg Sigma.fst h)
    have hs : (T.filter (fun z => ¬ P z)).image G ⊆ V := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨hz,h⟩ := mem_filter.mp hz
      obtain ⟨_,hm,_,_,hd⟩ := hm z hz
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hm,(not_le.mp h).trans_le (mem_indices.mp hd).2.1⟩,hd⟩
    have ht := sum_le_sum_of_subset_of_nonneg (f:=fun z => Λ z.2) hs
      (by intros; exact ArithmeticFunction.vonMangoldt_nonneg)
    rw [sum_image hi] at ht
    exact ht
  have hsum := add_le_add hsmall hlarge
  rw [sum_filter_add_sum_filter_not] at hsum
  unfold T U V Λ at hsum
  simp only [sum_sigma,ArithmeticFunction.vonMangoldt_sum,sum_const,nsmul_eq_mul] at hsum
  have h₁ : S ⊆ Ioc 0 N := by
    classical
    exact filter_subset ..
  have h₂ := sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => Real.log N - Real.log n) h₁
    (fun n h _ => sub_nonneg.mpr (Real.log_le_log
      (by exact_mod_cast (mem_Ioc.mp h).1) (by exact_mod_cast (mem_Ioc.mp h).2)))
  have h₃ := h₂.trans (log_error N)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h₃
  unfold S at hsum h₃
  linarith

private theorem small_div {r N Y : ℕ} (hY : 1 < Y) (hy : Y^64 ≤ N)
    {A : ℝ} (ha : 0 ≤ A)
    (ih : ∀ k < N, (#(indices r k):ℝ)*Real.log k ≤ A*k) :
    (∑ d ∈ Ioc 0 Y, (#(indices r (N/d)):ℝ)*ArithmeticFunction.vonMangoldt d) ≤
      A*N/2 := by
  have hN := (Nat.le_self_pow (by decide : 64 ≠ 0) Y).trans hy
  have hl := Real.log_pos (by exact_mod_cast hY : 1 < (Y:ℝ))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 4 * Real.log Y)
  rw [sum_mul]
  have hterm (d : ℕ) (hd : d ∈ Ioc 0 Y) :
      (#(indices r (N/d)):ℝ)*ArithmeticFunction.vonMangoldt d*(4*Real.log Y) ≤
        A*N*(ArithmeticFunction.vonMangoldt d/(d:ℝ)) := by
    obtain ⟨hd0,hdu⟩ := mem_Ioc.mp hd
    by_cases h : d = 1
    · simp [h]
    have hk := ih (N/d) (Nat.div_lt_self (by omega) (by omega))
    have hv : Y^4 ≤ N/d := by
      apply (Nat.le_div_iff_mul_le hd0).mpr
      refine (Nat.mul_le_mul_left (Y^4) hdu).trans ?_
      rw [← pow_succ]
      exact (Nat.pow_le_pow_right (by omega) (by decide : 4+1 ≤ 64)).trans hy
    have hv' := Real.log_le_log (by positivity : (0:ℝ) < (Y:ℝ)^4)
      (by exact_mod_cast hv : (Y:ℝ)^4 ≤ ↑(N/d:ℕ))
    rw [Real.log_pow,Nat.cast_ofNat] at hv'
    have hh := (mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg (α:=ℝ) #(indices r (N/d)))).trans
      (hk.trans (mul_le_mul_of_nonneg_left (Nat.cast_div_le (α:=ℝ)) ha))
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right hh
      (ArithmeticFunction.vonMangoldt_nonneg (n:=d))) ?_) <;> exact le_of_eq (by ring)
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (mangoldt_log _ (by omega : 0 < Y))
    (by positivity : 0 ≤ A * N)).trans (le_of_eq (by ring))

private theorem large_div :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r N Y : ℕ, r.Prime → 1 < Y → Y^64 ≤ N → N < (Y+1)^64 →
      (∑ m ∈ indices r N with Y < N/m,
        ∑ d ∈ indices r (N/m), ArithmeticFunction.vonMangoldt d) ≤ B * N := by
  obtain ⟨A,hA,ha⟩ := boost_gap
  obtain ⟨C,hC,hc⟩ := weighted
  refine ⟨A*C*Real.exp (1/2 + 2*K),by positivity,?_⟩
  intro r N Y hr hY hy hy'
  have hgap := ha r N Y hr hy hy'
  apply le_of_mul_le_mul_right _ (boost_pos r N)
  rw [sum_mul]
  let S := (indices r N).filter (fun m => Y < N/m)
  have hterm (m : ℕ) (hm : m ∈ S) :
      (∑ d ∈ indices r (N/m), ArithmeticFunction.vonMangoldt d) * boost r N ≤
        A*C*N*(1/(m:ℝ)) := by
    have hk := (mem_filter.mp hm).2
    have hle : boost r Y ≤ boost r (N/m) := Real.exp_le_exp.mpr
      (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_right hk.le))
        (by intros; positivity))
    have hl := hgap.trans (mul_le_mul_of_nonneg_left hle hA)
    have hh := hc r (N/m) hr (by omega)
    have hn := hh.trans (mul_le_mul_of_nonneg_left (Nat.cast_div_le (α:=ℝ)) hC)
    refine (mul_le_mul_of_nonneg_left hl
      (sum_nonneg (fun d (_ : d ∈ indices r (N/m)) =>
        (show 0 ≤ ArithmeticFunction.vonMangoldt d from ArithmeticFunction.vonMangoldt_nonneg)))).trans ?_
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hn hA).trans (le_of_eq (by ring)))
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  have hh : PrimeSieve.harmonic S ≤ PrimeSieve.harmonic (indices r N) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
  exact (mul_le_mul_of_nonneg_left (hh.trans (boost_harm r N hr)) (by positivity : 0 ≤ A*C*N)).trans
    (le_of_eq (by ring))

/-- Every prime base has O(N/log N) indices, with the same absolute constant. -/
theorem base_count :
    ∃ C : ℝ, 0 < C ∧ ∀ r N : ℕ, r.Prime →
      (#(indices r N):ℝ)*Real.log N ≤ C*N := by
  obtain ⟨B,hB,hb⟩ := large_div
  let C := 2 * (B+65)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro r N hr
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hl : Real.log N < 64
    · have hu : (#(indices r N):ℝ) ≤ N := by
        classical
        exact_mod_cast (show #(indices r N) ≤ N by simpa [indices] using card_filter_le (Ioc 0 N) (only r))
      rw [mul_comm C]
      exact mul_le_mul hu (by unfold C; linarith) (Real.log_natCast_nonneg _) (by positivity)
    have hlN := le_of_not_gt hl
    have hN' : N ≠ 0 := by intro h; simp [h] at hl
    have hpos : (0:ℝ) < N := by positivity
    let W := (range (N+1)).filter (fun k => k^64 ≤ N)
    have hw : W.Nonempty := ⟨0, by simp [W]⟩
    let Y := W.max' hw
    have hy : Y^64 ≤ N := (mem_filter.mp (max'_mem _ hw)).2
    have hy' : N < (Y+1)^64 := by
      by_contra! hle
      have hh : Y+1 ≤ N := (Nat.le_self_pow (by decide : 64 ≠ 0) _).trans hle
      have hmem : Y+1 ∈ W := mem_filter.mpr ⟨mem_range.mpr (by omega),hle⟩
      have : Y+1 ≤ Y := le_max' W _ hmem
      omega
    have hlog : Real.log N ≤ 64 * Real.log (Y+1:ℕ) := by
      have h := Real.log_le_log hpos (by exact_mod_cast hy'.le : (N:ℝ) ≤ ((Y+1:ℕ):ℝ)^64)
      rw [Real.log_pow] at h
      norm_num at h ⊢
      exact h
    have hy2 : 1 < Y := by
      by_contra! h
      have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < ((Y+1:ℕ):ℝ))
      have hy'' : (Y:ℝ) ≤ 1 := by exact_mod_cast h
      push_cast at hlog hh
      have hlog₂ := Real.log_le_log (by positivity : 0 < (Y:ℝ)+1) (by linarith : (Y:ℝ)+1 ≤ 2)
      linarith [Real.log_two_lt_d9]
    have h := log_weight (r:=r) (N:=N) (Y:=Y) hr
    have hsmall := small_div hy2 hy hC.le ih
    have hlarge := hb r N Y hr hy2 hy hy'
    unfold C at *
    linarith [Nat.cast_nonneg (α:=ℝ) N]

end A211384Strong
