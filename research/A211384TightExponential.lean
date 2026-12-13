import A211384TightDifference

/-!
# A discrete second derivative bound for reciprocal phases

Sort adjacent differences by their integer parts. Near either integer
endpoint, spacing bounds the number of terms. In the middle, monotonicity
gives the first difference estimate.
-/

noncomputable section
namespace A211384Tight
open A211384Box Finset
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

private theorem count {x : ℕ → ℝ} {s : Finset ℕ} {d U θ : ℝ}
    (hd : 0<d) (hU : 0<U) (hθ : 0<θ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → θ*((j:ℝ)-i)/U^3 ≤ x i-x j ∧ x i-x j ≤ d) :
    (#s:ℝ) ≤ d*U^3/θ+1 := by
  rcases s.eq_empty_or_nonempty with h₀|h₀
  · rw [h₀,card_empty,Nat.cast_zero]; positivity
  let l := s.min' h₀
  let r := s.max' h₀
  have hl : l ∈ s := min'_mem s h₀
  have hr : r ∈ s := max'_mem s h₀
  have hlr : l ≤ r := min'_le s _ hr
  have hs : s ⊆ Icc l r := fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
  have h₁ : (#s:ℝ) ≤ (#(Icc l r):ℝ) := by exact_mod_cast card_le_card hs
  rw [Nat.card_Icc,Nat.cast_sub (by omega : l ≤ r+1),Nat.cast_add,Nat.cast_one] at h₁
  obtain ⟨h₂,h₃⟩ := h l hl r hr hlr
  have h₄ : (r:ℝ)-l ≤ d*U^3/θ := by
    rw [le_div_iff₀ hθ,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (h₂.trans h₃)
  linarith

private theorem level {x : ℕ → ℝ} {L R : ℕ} {d U θ : ℝ} (j : ℤ)
    (hd : 0<d) (hU : 0<U) (hθ : 0<θ)
    (f : ℕ → ℂ) (hf : ∀ i, ‖f i‖=1)
    (hstep : ∀ i ∈ Ico L R, f (i+1)=f i*E (x i))
    (hs : ∀ i ∈ Ico L R, ∀ k ∈ Ico L R, i ≤ k → θ*((k:ℝ)-i)/U^3 ≤ x i-x k) :
    ‖∑ i ∈ (Ico L R).filter (fun i => ⌊x i⌋=j), f i‖ ≤ 1/d+2*(d*U^3/θ+1) := by
  let s := (Ico L R).filter (fun i => ⌊x i⌋=j)
  let low (i : ℕ) : Prop := x i < j+d
  let high (i : ℕ) : Prop := j+1-d < x i
  let mid (i : ℕ) : Prop := ¬low i ∧ ¬ high i
  classical
  let u := s.filter mid
  have h₀ (i : ℕ) (hi : i ∈ s) : i∈Ico L R ∧ j ≤ x i ∧ x i < j+1 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    rw [←h₂]
    exact ⟨h₁,Int.floor_le _,Int.lt_floor_add_one _⟩
  have h₁ (i : ℕ) (hi : i ∈ u) : i∈Ico L R ∧ j+d ≤ x i ∧ x i ≤ j+1-d := by
    obtain ⟨h,h',h''⟩ := mem_filter.mp hi
    exact ⟨(h₀ i h).1,le_of_not_gt h',le_of_not_gt h''⟩
  have hc (i) (hi : i ∈ Ico L R) (k) (hk : k ∈ Ico L R) (hik : i ≤ k) : x k ≤ x i :=
    sub_nonneg.mp (le_trans (by exact div_nonneg (mul_nonneg hθ.le
      (sub_nonneg.mpr (by exact_mod_cast hik))) (by positivity)) (hs i hi k hk hik))
  have hu : ‖∑ i ∈ u, f i‖ ≤ 1/d := by
    rcases u.eq_empty_or_nonempty with he|he
    · rw [he,sum_empty,norm_zero];positivity
    let l := u.min' he
    let r := u.max' he
    have hl := h₁ l (min'_mem u he)
    have hr := h₁ r (max'_mem u he)
    have hlr : l ≤ r := min'_le u _ (max'_mem u he)
    have heq : u = Ico l (r+1) := by
      ext i
      constructor
      · intro hi
        exact mem_Ico.mpr ⟨min'_le _ _ hi, Nat.lt_succ_of_le (le_max' _ _ hi)⟩
      intro hi
      obtain ⟨hli,hir⟩ := mem_Ico.mp hi
      have hi' : i∈Ico L R := mem_Ico.mpr ⟨(mem_Ico.mp hl.1).1.trans hli,
        (Nat.le_of_lt_succ hir).trans_lt (mem_Ico.mp hr.1).2⟩
      have ha := hc l hl.1 i hi' hli
      have hb := hc i hi' r hr.1 (by omega)
      have hⱼ : ⌊x i⌋=j := Int.floor_eq_iff.mpr
        ⟨by linarith [hr.2.1],by linarith [hl.2.2]⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi',hⱼ⟩,
        not_lt_of_ge (hr.2.1.trans hb),not_lt_of_ge (ha.trans hl.2.2)⟩
    rw [heq]
    rw [heq] at h₁
    exact run hd (Nat.lt_succ_of_le hlr) hf (fun i hi => hstep i (h₁ i hi).1)
      (fun i hi => (h₁ i hi).2.1) (fun i hi => (h₁ i hi).2.2)
      (fun i hi k hk => hc i (h₁ i hi).1 k (h₁ k hk).1)
  have hl : (#(s.filter low):ℝ) ≤ d*U^3/θ+1 := by
    apply count (x:=x) hd hU hθ
    intro i hi k hk hik
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    unfold low at hi'
    exact ⟨hs i (h₀ _ hi).1 k (h₀ _ hk).1 hik, by linarith [(h₀ _ hk).2.1]⟩
  have hh : (#(s.filter high):ℝ) ≤ d*U^3/θ+1 := by
    apply count (x:=x) hd hU hθ
    intro i hi k hk hik
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    unfold high at hk'
    exact ⟨hs i (h₀ _ hi).1 k (h₀ _ hk).1 hik, by linarith [(h₀ _ hi).2.2]⟩
  have ho : s.filter (fun i => ¬mid i) ⊆ s.filter low ∪ s.filter high := by
    intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    by_cases hl : low i
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h,hl⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨h,Classical.byContradiction fun hh => h' ⟨hl,hh⟩⟩))
  have h₂ := (card_le_card ho).trans (card_union_le ..)
  change ‖∑ i ∈ s, f i‖ ≤ _
  rw [←sum_filter_add_sum_filter_not s mid f]
  apply (norm_add_le ..).trans
  apply (add_le_add hu (norm_sum_le ..)).trans
  simp only [hf,sum_const,nsmul_eq_mul,mul_one]
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr h₂
  rw [Nat.cast_add] at h₃
  linarith


private theorem reciprocal_pos {L R : ℕ} {θ M U d : ℝ}
    (hd : 0<d) (hM : 0<M) (hU : 0<U) (ht : 0 < θ)
    (hl : M ≤ L) (hr : (R:ℝ) ≤ U) (hu : U ≤ (63/50)*M) :
    ‖∑ m ∈ Ico L R, E (-(θ/m))‖ ≤ (2/5*(θ/M^2)+2) * (1/d+2*(d*U^3/θ+1)) := by
  let x (i : ℕ) := θ/((i:ℝ)*(i+1))
  have hx (i) (hi : i∈Ico L R) : M ≤ (i:ℝ) ∧ (i:ℝ)+1 ≤ U :=
    ⟨hl.trans (by exact_mod_cast (mem_Ico.mp hi).1),
     le_trans (by exact_mod_cast (mem_Ico.mp hi).2 : (i:ℝ)+1 ≤ R) hr⟩
  have hs (i) (hi : i∈Ico L R) (k) (hk : k∈Ico L R) (hik : i≤k) :
      θ*((k:ℝ)-i)/U^3 ≤ x i - x k := by
    have hi' := hM.trans_le (hx _ hi).1
    have hk' := hM.trans_le (hx _ hk).1
    have h : (i:ℝ) ≤ k := by exact_mod_cast hik
    have h₁ := (hx _ hk).2
    have h₂ : θ*((k:ℝ)-i)/U^3 ≤ θ/((i:ℝ)*(k+1))-θ/((k:ℝ)*(k+1)) := by
      rw [show θ/((i:ℝ)*(k+1))-θ/((k:ℝ)*(k+1))=θ*(k-i)/(i*k*(k+1)) by field_simp]
      apply div_le_div_of_nonneg_left (by exact mul_nonneg ht.le (sub_nonneg.mpr h))
        (by positivity)
      rw [pow_succ,sq]
      gcongr <;> linarith
    apply h₂.trans
    unfold x
    gcongr
  have hstep (i) (hi : i∈Ico L R) : E (-(θ/((i+1:ℕ):ℝ))) = E (-(θ/i))*E (x i) := by
    have hi' := hM.trans_le (hx _ hi).1
    rw [← E_add,Nat.cast_add,Nat.cast_one]
    unfold x
    congr 1
    field_simp
    ring
  let s := Icc ⌊3/5*(θ/M^2)⌋₊ ⌊θ/M^2⌋₊
  have hm : ∀ i∈Ico L R, ⌊x i⌋.toNat ∈ s := by
    intro i hi
    have h₀ := (hx i hi).1
    have h₁ := hM.trans_le h₀
    have h₂ : x i ≤ θ/M^2 := by
      unfold x
      apply div_le_div_of_nonneg_left ht.le (by positivity)
      rw [sq];gcongr;linarith
    have h₃ : 3/5*(θ/M^2) ≤ x i := by
      apply le_trans _ (show θ/U^2 ≤ x i by
        unfold x
        apply div_le_div_of_nonneg_left ht.le (by positivity)
        rw [sq]
        gcongr <;> linarith [(hx _ hi).2])
      field_simp
      nlinarith [pow_le_pow_left₀ hU.le hu 2]
    rw [Int.floor_toNat]
    exact mem_Icc.mpr ⟨Nat.floor_mono h₃,Nat.floor_mono h₂⟩
  rw [←sum_fiberwise_of_maps_to (g:=fun i => ⌊x i⌋.toNat) hm]
  apply (norm_sum_le ..).trans
  apply le_trans (b:= ∑ _j ∈ s, (1/d+2*(d*U^3/θ+1)))
  · apply sum_le_sum
    intro j _
    have he :
        (Ico L R).filter (fun i => ⌊x i⌋.toNat=j) =
        (Ico L R).filter (fun i => ⌊x i⌋=(j:ℤ)) := by
      apply filter_congr
      intro i hi
      have h : 0 ≤ ⌊x i⌋ := Int.floor_nonneg.mpr (by unfold x;positivity)
      omega
    rw [he]
    exact level j hd hU ht _ (by simp) hstep hs
  have h₁ : ⌊3/5*(θ/M^2)⌋₊ ≤ ⌊θ/M^2⌋₊+1 :=
    (Nat.floor_mono (mul_le_of_le_one_left (by positivity) (by norm_num))).trans (Nat.le_succ _)
  rw [sum_const,nsmul_eq_mul,show #s=⌊θ/M^2⌋₊+1-⌊3/5*(θ/M^2)⌋₊ from Nat.card_Icc _ _,
    Nat.cast_sub h₁,Nat.cast_add,Nat.cast_one]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [Nat.lt_floor_add_one (3/5*(θ/M^2)),Nat.floor_le (by positivity : 0 ≤ θ/M^2)]

theorem reciprocal {L R : ℕ} {θ M U d : ℝ}
    (hd : 0<d) (hM : 0<M) (hU : 0<U) (ht : θ≠0)
    (hl : M ≤ L) (hr : (R:ℝ) ≤ U) (hu : U ≤ (63/50)*M) :
    ‖∑ m ∈ Ico L R, E (θ/m)‖ ≤ (2/5*(|θ|/M^2)+2) * (1/d+2*(d*U^3/|θ|+1)) := by
  have h := reciprocal_pos hd hM hU (abs_pos.mpr ht) hl hr hu
  rcases lt_or_gt_of_ne ht with ht'|ht'
  · simpa only [abs_of_neg ht',neg_div,neg_neg] using h
  rw [abs_of_pos ht'] at h ⊢
  simpa only [←E_conj,←map_sum,Complex.norm_conj] using h

end A211384Tight
