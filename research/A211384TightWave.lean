import A211384TightBilinear
import A211384TightMoments

/-!
# Vaughan's identity with the block length equal to the cutoff

The two triangles used in A211384BoxSplit here use d>K in place
of d>K². The harmonic weights in Cauchy–Schwarz need only d>K.
-/

noncomputable section
namespace A211384Tight
open A211384Box A211384Vaughan Finset ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.zeta
set_option maxHeartbeats 1500000

variable {b c : ℝ} {p K d e L R N δ j : ℕ} {h : ℝ}

private theorem light (A : Parameters b c p K h) :
    ‖bilinear b c h p (smallMu K) log‖ ≤ 4 * budget c p ^ 2 / K ∧
    ‖bilinear b c h p (smallPair K) ζ‖ ≤ 4 * budget c p ^ 2 / K := by
  constructor
  · apply rows_le A.hp A.positive (by norm_num)
    intro d hd hne
    have hd₀ := (mem_Ioc.mp hd).1
    have hd' : d ≤ K^2 := by
      apply le_trans _ (Nat.le_self_pow (by decide : 2 ≠ 0) K)
      exact le_of_not_gt fun h => hne (low_zero _ h)
    have hL : 0 < lower b p d := Nat.succ_pos _
    have hR : lower b p d ≤ lower c p d :=
      Nat.succ_le_succ (Nat.div_le_div_right (Nat.floor_mono
        (mul_le_mul_of_nonneg_right A.ordered.le (Nat.cast_nonneg p))))
    have h₁ := log_weight hL hR (fun m => E (h*phase p (d*m)))
      (fun _ hi _ => short_row A hd₀ hd' hi le_rfl)
    have h₂ := log_le_budget (c:=c) (p:=p) (d:=lower c p d)
      (Nat.succ_le_succ (Nat.div_le_self ..)) (Nat.succ_pos _)
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (smallMu_bound ..))
    exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
  apply rows_le A.hp A.positive (by norm_num)
  intro d hd hne
  obtain ⟨hd₀,hd₁⟩ := mem_Ioc.mp hd
  have hd' : d ≤ K^2 := le_of_not_gt fun h => hne (smallPair_zero h)
  have he : ∀ m ∈ Ico (lower b p d) (lower c p d),
      (((ζ : ArithmeticFunction ℝ) m):ℂ)*E (h*phase p (d*m)) =
        E (h*phase p (d*m)) := by
    intro m hm
    have h₁ := (mem_Ico.mp hm).1
    have h₂ : 0 < lower b p d := Nat.succ_pos _
    rw [natCoe_apply,zeta_apply_ne (by omega : m ≠ 0)]
    simp
  rw [sum_congr rfl he]
  exact mul_le_mul ((smallPair_bound ..).trans (log_le_budget (by omega) hd₀))
    (short_row A hd₀ hd' le_rfl le_rfl) (norm_nonneg _) (budget_pos ..).le

private def row (b c : ℝ) (h : ℝ) (p K δ : ℕ) (g : ℕ → ℝ) (d m : ℕ) : ℂ :=
  if K < d ∧ m ∈ J b c p δ d then (g d:ℂ)*E (h*phase p (d*m)) else 0

private def tri (b c : ℝ) (h : ℝ) (p K δ : ℕ) (f g : ℕ → ℝ) :=
  (∑ j ∈ range (⌊c*p⌋₊+1), ∑ m ∈ Ioc 0 ⌊c*p⌋₊,
    (f m:ℂ)*∑ d ∈ S K ⌊c*p⌋₊ j, row b c h p K δ g d m) / (p:ℂ)

private theorem regroup (b c : ℝ) (h : ℝ) (p K δ : ℕ) (f g : ℕ → ℝ) :
    tri b c h p K δ f g =
      ∑ m ∈ Ioc 0 ⌊c*p⌋₊, ∑ d ∈ Ioc 0 ⌊c*p⌋₊,
        (f m:ℂ)*row b c h p K δ g d m / (p:ℂ) := by
  unfold tri S
  rw [sum_comm, Finset.sum_div]
  have hmap (d : ℕ) (hd : d ∈ Ioc 0 ⌊c*p⌋₊) : d/K ∈ range (⌊c*p⌋₊+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self ..).trans (mem_Ioc.mp hd).2))
  apply sum_congr rfl
  intro m _
  rw [← mul_sum, sum_fiberwise_of_maps_to (g:=fun d => d/K) hmap, mul_sum, Finset.sum_div]

private theorem split_tri (b c : ℝ) (h : ℝ) (p K : ℕ) (f g : ArithmeticFunction ℝ)
    (hf : ∀ n ≤ K, f n = 0) (hg : ∀ n ≤ K, g n = 0) :
    bilinear b c h p f g =
      tri b c h p K 0 f g + tri b c h p K 1 g f := by
  rw [regroup, regroup, sum_comm (f := fun d m =>
    (g d:ℂ) * row b c h p K 1 f m d / (p:ℂ)), ← sum_add_distrib]
  unfold bilinear region
  rw [sum_filter, sum_product]
  apply sum_congr rfl
  intro m hm
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  unfold row
  simp only [mem_J (mem_Ioc.mp hd).1,mem_J (mem_Ioc.mp hm).1,mul_comm d m]
  by_cases ht : m*d ∈ band b c p
  · rcases le_or_gt d m with hdm|hdm
    · have hn : ¬ m+1 ≤ d := by omega
      by_cases hk : K < d
      · simp only [ht,hk,add_zero,hdm,hn,and_true,and_false,ite_true,ite_false]
        push_cast
        ring
      · simp [hk,hg d (by omega),hn]
    · have hn : m+1 ≤ d := by omega
      by_cases hk : K < m
      · simp only [ht,hk,add_zero,hdm.not_ge,hn,and_true,and_false,ite_true,ite_false]
        push_cast
        ring
      · simp [hk,hf m (by omega),hdm.not_ge]
  · simp [ht]

private theorem block {M N : ℕ} {B D : ℝ} (hK : 0<K) (hN : (N:ℝ)≤B)
    (f g : ℕ → ℝ) (Z : ℕ → ℕ → ℂ)
    (hblock : ∀ j ∈ range (N+1), ∑ m ∈ Ioc 0 M, ‖Z j m‖^2 ≤
      D * ∑ d ∈ S K N j, |g d|^2 / d)
    (hzero : ∀ j m : ℕ, N/m/K < j ∨ N/(K+1) < m → Z j m = 0) :
    ‖∑ j ∈ range (N+1), ∑ m ∈ Ioc 0 M, (f m:ℂ)*Z j m‖^2 ≤
      2*(B/K)*moment M f*(D*moment N g) := by
  let s := range (N+1) ×ˢ Ioc 0 M
  let t m := (range (N+1)).filter fun j => j≤N/m/K ∧ m≤N/(K+1)
  have hB := (Nat.cast_nonneg N).trans hN
  have hcnt (m) (hm : m∈Ioc 0 M) : (#(t m):ℝ) ≤ 2*(B/K)/m := by
    by_cases hs : m≤N/(K+1)
    · have hm' := (mem_Ioc.mp hm).1
      have hv := Nat.div_pos ((Nat.mul_le_mul_left m (Nat.le_succ K)).trans
        ((Nat.le_div_iff_mul_le (by positivity)).mp hs)) (Nat.mul_pos hm' hK)
      rw [←Nat.div_div_eq_div_mul] at hv
      have hu : #(t m) ≤ N/m/K+1 := by
        apply le_trans _ (card_range _).le
        exact card_le_card (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2.1))
      apply le_trans (b:=2*((N/m/K:ℕ):ℝ)) (by
        exact_mod_cast (show #(t m) ≤ 2*(N/m/K) by omega))
      rw [Nat.div_div_eq_div_mul]
      apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_div_le (α:=ℝ)) (by norm_num : (0:ℝ)≤2))
      rw [Nat.cast_mul,mul_comm (m:ℝ),←mul_div_assoc,←div_div,←mul_div_assoc]
      gcongr
    have he : t m = ∅ := by ext j;simp [t,hs]
    rw [he,card_empty,Nat.cast_zero];positivity
  let F (q : ℕ × ℕ) := if q.1∈t q.2 then |f q.2| else 0
  let G (q : ℕ × ℕ) := ‖Z q.1 q.2‖
  have hsum : ‖∑ j ∈ range (N+1), ∑ m ∈ Ioc 0 M, (f m:ℂ)*Z j m‖ ≤
      ∑ q∈s, F q*G q := by
    rw [←sum_product' _ _ (fun j m => (f m:ℂ)*Z j m)]
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    rintro ⟨j,m⟩ h
    obtain ⟨hj,hm⟩ := mem_product.mp h
    simp only [F,G,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    split
    · exact le_rfl
    · rename_i hn
      rw [show Z j m=0 by apply hzero;by_contra! hh;exact hn (mem_filter.mpr ⟨hj,hh⟩)]
      simp
  apply (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans
  apply (sum_mul_sq_le_sq_mul_sq s F G).trans
  apply mul_le_mul _ _ (by unfold G;positivity) (by unfold moment;positivity)
  · rw [sum_product,sum_comm,moment,mul_sum]
    apply sum_le_sum
    intro m hm
    simp only [F,ite_pow,zero_pow (by decide : 2≠0),←sum_filter,sum_const,nsmul_eq_mul]
    rw [filter_mem_eq_inter,inter_eq_right.mpr (show t m ⊆ range (N+1) from filter_subset ..)]
    apply (mul_le_mul_of_nonneg_right (hcnt _ hm) (sq_nonneg _)).trans
    exact le_of_eq (by ring)
  rw [sum_product]
  apply (sum_le_sum hblock).trans
  have hmap (d) (hd : d∈Ioc 0 N) : d/K ∈ range (N+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self ..).trans (mem_Ioc.mp hd).2))
  rw [←mul_sum]
  exact le_of_eq (congrArg (D*·) (sum_fiberwise_of_maps_to (g:=fun d => d/K) hmap _))

private theorem row_eq (hd : K < d) (he : K < e) (g : ℕ → ℝ) :
    corr (Ioc 0 ⌊c*p⌋₊) (row b c h p K δ g) d e =
      (g d:ℂ)*(g e:ℂ)*∑ m ∈ J b c p δ d ∩ J b c p δ e,
        E (h*phase p (d*m)) * conj (E (h*phase p (e*m))) := by
  have hsub : J b c p δ d ∩ J b c p δ e ⊆ Ioc 0 ⌊c*p⌋₊ :=
    fun _ hm => J_mem (Nat.zero_le _ |>.trans_lt hd) (mem_inter.mp hm).1
  rw [corr,← sum_subset hsub, mul_sum]
  · apply sum_congr rfl
    intro m hm
    obtain ⟨hm₁,hm₂⟩ := mem_inter.mp hm
    simp only [row,ite_eq_left (And.intro hd hm₁),ite_eq_left (And.intro he hm₂),
      map_mul,Complex.conj_ofReal]
    ring
  · intro m _ hm
    rw [mem_inter] at hm
    by_cases ht : m ∈ J b c p δ d
    · simp [row,show m ∉ J b c p δ e from fun he' => hm ⟨ht,he'⟩]
    · simp [row,ht]

private theorem row_zero (hsmall : ¬K < d ∨ ¬K < e) (g : ℕ → ℝ) :
    corr (Ioc 0 ⌊c*p⌋₊) (row b c h p K δ g) d e = 0 := by
  rcases hsmall with ht|ht <;> simp [corr,row,ht]

private theorem row_diag (hc : 0 < c) (g : ℕ → ℝ) :
    ‖corr (Ioc 0 ⌊c*p⌋₊) (row b c h p K δ g) d d‖ ≤ c*p*(|g d|^2 / d) := by
  by_cases hd : K < d
  · rw [row_eq hd hd,inter_self,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      ← sq]
    have hcard : ((J b c p δ d).card : ℝ) ≤ c*p / d := by
      apply le_trans _ (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity))
      apply le_trans _ (Nat.cast_div_le (m:=⌊c*p⌋₊) (n:=d))
      rw [J,Nat.card_Ico, Nat.cast_le]
      unfold lower
      exact Nat.sub_le_iff_le_add.mpr (Nat.add_le_add_left (le_max_of_le_right (Nat.succ_pos _)) _)
    apply le_trans _ (show |g d|^2 * (c*p/d) ≤ c*p*(|g d|^2/d) by apply le_of_eq; ring)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (norm_sum_le ..).trans ?_
    simpa [norm_mul] using hcard
  rw [row_zero (Or.inl hd),norm_zero]
  positivity

private theorem row_off (A : Parameters b c p K h) (hde : d < e) (he : e ≤ d+K) (g : ℕ → ℝ) :
    ‖corr (Ioc 0 ⌊c*p⌋₊) (row b c h p K δ g) d e‖ ≤
      (4 * p / K) * (|g d|^2/d + |g e|^2/e) := by
  have hK := A.positive
  by_cases hd : K < d
  case neg =>
    rw [row_zero (Or.inl hd),norm_zero]
    positivity
  have hkd : K ≤ d := hd.le
  have hd' := hK.trans_le hkd
  have he' := hd'.trans hde
  rw [row_eq hd (hd.trans hde),norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  rcases (J b c p δ d ∩ J b c p δ e).eq_empty_or_nonempty with h₀|⟨m,hm⟩
  · rw [h₀,sum_empty,norm_zero,mul_zero]
    positivity
  have hep : (e:ℝ)^2 ≤ 5 * p := by
    obtain ⟨hem,htm⟩ := (mem_J he').mp (mem_inter.mp hm).2
    have hce : e^2 ≤ ⌊c*p⌋₊ := by
      rw [sq]
      exact (Nat.mul_le_mul_left e (by omega : e ≤ m)).trans (band_mem.mp htm).2
    have hc₀ := A.hc
    apply le_trans _ (mul_le_mul_of_nonneg_right A.upper (Nat.cast_nonneg p))
    exact le_trans (by exact_mod_cast hce) (Nat.floor_le (by positivity))
  rw [J,J,Ico_inter_Ico]
  refine (mul_le_mul_of_nonneg_left
    (long_row A hkd hde he hep
      (le_max_of_le_left (le_max_right _ _)) (min_le_left _ _)) (by positivity)).trans ?_
  have hw := weight_pair hd' hde (he.trans (Nat.add_le_add_left hkd d)) (g d) (g e)
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (by positivity :
    (0:ℝ) ≤ 4 * p / K))
  apply le_of_eq
  ring


private theorem normalize {S : ℂ} {c D : ℝ} {p K : ℕ} {F G : ℝ}
    (hc : 0 < c) (hD : 0 ≤ D) (hp : 0 < p)
    (hf : F ≤ 2 * budget c p ^ 2) (hg : G ≤ 2 * budget c p ^ 2) (hg₀ : 0 ≤ G)
    (hs : ‖S‖^2 ≤ 2*(c*p/K)*F*(D*p*G)) :
    ‖S / (p:ℂ)‖^2 ≤ 8*c*D * (budget c p ^ 4 / K) := by
  rw [norm_div, Complex.norm_natCast, div_pow]
  apply (div_le_div_of_nonneg_right hs (by positivity)).trans
  calc
    _ ≤ 2*(c*p/K)*(2*budget c p ^ 2)*(D*p*(2*budget c p ^ 2))/(p:ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hf (by positivity))
        (mul_le_mul_of_nonneg_left hg (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      rw [div_eq_iff (by positivity)]
      ring

private theorem tri_bound (A : Parameters b c p K h) (δ : ℕ) {f g : ℕ → ℝ}
    (hf : moment ⌊c*p⌋₊ f ≤ 2 * budget c p ^ 2) (hg : moment ⌊c*p⌋₊ g ≤ 2 * budget c p ^ 2) :
    ‖tri b c h p K δ f g‖^2 ≤ 520 * (budget c p^4/K) := by
  have hc := A.hc
  have hk := A.positive
  have hb := budget_pos c p
  apply le_trans (b:= 8*c*(c+2*4) * (budget c p^4/K))
  · apply normalize A.hc (by positivity) A.hp hf hg (moment_nonneg _ _)
    apply block hk (Nat.floor_le (by positivity))
    · intro j _
      rw [add_mul,mul_assoc 2]
      exact gram (row b c h p K δ g) (fun d => |g d|^2/d) hk (S_card hk)
        (by positivity) (fun _ _ => by positivity)
        (fun _ _ => row_diag hc g)
        (fun _ hd _ he hde => row_off A hde (S_gap hk hd he) g)
    intro j m hz
    apply sum_eq_zero
    intro d hd
    obtain ⟨hd,hj⟩ := mem_filter.mp hd
    have hd' := (mem_Ioc.mp hd).1
    unfold row
    apply ite_eq_right
    rintro ⟨hk,hm⟩
    obtain ⟨h₁,h₂⟩ := (mem_J hd').mp hm
    have hdm := (band_mem.mp h₂).2
    rcases hz with h|h
    · have hle := (Nat.le_div_iff_mul_le (show 0 < m by omega)).mpr hdm
      have : d/K ≤ ⌊c*p⌋₊/m/K := Nat.div_le_div_right hle
      omega
    have h₃ : m*(K+1) ≤ ⌊c*p⌋₊ :=
      (Nat.mul_le_mul_left m hk).trans (by rwa [mul_comm])
    exact h.not_ge ((Nat.le_div_iff_mul_le (by positivity)).mpr h₃)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [A.upper]

theorem wave_small (A : Parameters b c p K h)
    (hb' : 30 ≤ budget c p) (hl : budget c p^4 / K ≤ 1 / (4*10^12)) :
    ‖wave b c h p Λ‖ ≤ 24 / 10^6 := by
  have hN := A.positive.trans_le (A.cut.trans (Nat.floor_mono
    (mul_le_mul_of_nonneg_right A.ordered.le (Nat.cast_nonneg p))))
  have hk := A.positive
  have hb := budget_one c p
  have h₀ : 4 * budget c p^2 / K ≤ 1/10^7 := by
    rw [mul_div_assoc]
    have hl' := (div_le_div_of_nonneg_right (pow_le_pow_right₀ hb
      (by decide : 2≤4)) (Nat.cast_nonneg (α:=ℝ) K)).trans hl
    linarith only [hl']
  have h₁ := (light A).1.trans h₀
  have h₂ := (light A).2.trans h₀
  have hp : K^6≤p := (Nat.le_mul_of_pos_left _ (by decide : 0<10^14)).trans A.size
  have hu : K^6≤⌊c*p⌋₊ := Nat.le_floor (le_trans (by exact_mod_cast hp)
    (le_mul_of_one_le_left (by positivity) (A.lower.trans A.ordered.le)))
  have f := Moments.mu hk hu hb'
  have g := Moments.high_log K hN
  have h₃ := le_of_sq_le_sq ((tri_bound A 0 f g).trans (by
    linarith only [hl] : 520 * (budget c p^4/K) ≤ (115/10^7)^2))
    (by norm_num : (0:ℝ) ≤ 115/10^7)
  have h₄ := le_of_sq_le_sq ((tri_bound A 1 g f).trans (by
    linarith only [hl] : 520 * (budget c p^4/K) ≤ (115/10^7)^2))
    (by norm_num : (0:ℝ) ≤ 115/10^7)
  rw [wave_split c h A.cut,wave_mul,wave_mul,wave_mul,split_tri _ _ _ _ K _ _
      (fun _ hn => longMu_zero hn) (fun _ hn => high_zero _ hn)]
  refine ((norm_add_le ..).trans (add_le_add (norm_sub_le ..) (norm_add_le ..))).trans ?_
  linarith only [h₁,h₂,h₃,h₄]

end A211384Tight
