import A211384TightBilinear
import A211384TightMoments

/-!
# Vaughan's identity with harmonic weights and a shifted section

The two triangles used in A211384BoxSplit here use d>30K in place
of d>K². Each m has at most bp/(3Km) nonempty blocks.
-/

noncomputable section
namespace A211384Tight
open A211384Box A211384Vaughan Finset ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.zeta
set_option maxHeartbeats 1500000

variable {b c : ℝ} {p K d e L R N δ j : ℕ} {h : ℝ}

private theorem light (A : Parameters b c p K h) :
    ‖bilinear b c h p (smallMu (30*K)) log‖ ≤ (b/16) * budget c p ^ 2 / K ∧
    ‖bilinear b c h p (smallPair (30*K)) ζ‖ ≤ (b/16) * budget c p ^ 2 / K := by
  have hb := A.hb
  constructor
  · apply rows_le A.hp A.positive (by positivity)
    intro d hd hne
    have hd₀ := (mem_Ioc.mp hd).1
    have hd' : d ≤ (30*K)^2 := by
      apply le_trans _ (Nat.le_self_pow (by decide : 2 ≠ 0) (30*K))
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
  apply rows_le A.hp A.positive (by positivity)
  intro d hd hne
  obtain ⟨hd₀,hd₁⟩ := mem_Ioc.mp hd
  have hd' : d ≤ (30*K)^2 := le_of_not_gt fun h => hne (smallPair_zero h)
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
  if 30*K < d ∧ m ∈ J b c p δ d then (g d:ℂ)*E (h*phase p (d*m)) else 0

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
    (hf : ∀ n ≤ 30*K, f n = 0) (hg : ∀ n ≤ 30*K, g n = 0) :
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
      by_cases hk : 30*K < d
      · simp only [ht,hk,add_zero,hdm,hn,and_true,and_false,ite_true,ite_false]
        push_cast
        ring
      · simp [hk,hg d (by omega),hn]
    · have hn : m+1 ≤ d := by omega
      by_cases hk : 30*K < m
      · simp only [ht,hk,add_zero,hdm.not_ge,hn,and_true,and_false,ite_true,ite_false]
        push_cast
        ring
      · simp [hk,hf m (by omega),hdm.not_ge]
  · simp [ht]

private theorem block {M N : ℕ} {B D : ℝ} (hK : 0<K) (hB : 0≤B)
    (f g : ℕ → ℝ) (Z : ℕ → ℕ → ℂ)
    (hblock : ∀ j ∈ range (N+1), ∑ m ∈ Ioc 0 M, ‖Z j m‖^2 ≤
      D * ∑ d ∈ S K N j, |g d|^2 / d)
    (hsupp : ∀ j m : ℕ, Z j m ≠ 0 → 30≤j ∧
      (j:ℝ)*K*m ≤ 5*B/4 ∧ B ≤ ((j:ℝ)+1)*K*m) :
    ‖∑ j ∈ range (N+1), ∑ m ∈ Ioc 0 M, (f m:ℂ)*Z j m‖^2 ≤
      B/(3*K)*moment M f*(D*moment N g) := by
  classical
  let s := range (N+1) ×ˢ Ioc 0 M
  let t m := (range (N+1)).filter fun j => Z j m ≠ 0
  have hcnt (m) (hm : m∈Ioc 0 M) : (#(t m):ℝ) ≤ B/(3*K)/m := by
    have hm' := (mem_Ioc.mp hm).1
    rcases (t m).eq_empty_or_nonempty with h|h
    · rw [h,card_empty,Nat.cast_zero];positivity
    let a := (t m).min' h
    let b := (t m).max' h
    have ha := (t m).min'_mem h
    have hb := (t m).max'_mem h
    have hab : a≤b := min'_le _ _ hb
    have hsub : t m ⊆ Icc a b :=
      fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
    have hsize : #(t m)+a ≤ b+1 := by
      have hl := card_le_card hsub
      rw [Nat.card_Icc] at hl
      omega
    have hsize' : (#(t m):ℝ)+a ≤ b+1 := by exact_mod_cast hsize
    have h₁ : B ≤ ((a:ℝ)+1)*K*m := (hsupp _ _ (mem_filter.mp ha).2).2.2
    have h₂ : (b:ℝ)*K*m ≤ 5*B/4 := (hsupp _ _ (mem_filter.mp hb).2).2.1
    have h₃ : 30≤(b:ℝ) := by exact_mod_cast (hsupp _ _ (mem_filter.mp hb).2).1
    rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    have hm₀ : 0≤(K:ℝ)*m := by positivity
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hsize' hm₀,
      mul_le_mul_of_nonneg_right h₃ hm₀]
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
      rw [show Z j m=0 by by_contra hh;exact hn (mem_filter.mpr ⟨hj,hh⟩)]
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

private theorem row_eq (hd : 30*K < d) (he : 30*K < e) (g : ℕ → ℝ) :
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

private theorem row_zero (hsmall : ¬30*K < d ∨ ¬30*K < e) (g : ℕ → ℝ) :
    corr (Ioc 0 ⌊c*p⌋₊) (row b c h p K δ g) d e = 0 := by
  rcases hsmall with ht|ht <;> simp [corr,row,ht]

private theorem row_diag (A : Parameters b c p K h) (g : ℕ → ℝ) :
    ‖corr (Ioc 0 ⌊c*p⌋₊) (row b c h p K δ g) d d‖ ≤
      (26*b/100)*p*(|g d|^2 / d) := by
  have hb := A.hb
  have hc := A.hc
  by_cases hd : 30*K < d
  · rw [row_eq hd hd,inter_self,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      ← sq]
    have hd₀ : 0<d := by omega
    have hp := A.hp
    have hcard : ((J b c p δ d).card : ℝ) ≤ (26*b/100)*p / d := by
      rcases (J b c p δ d).eq_empty_or_nonempty with he|⟨m,hm⟩
      · rw [he,card_empty,Nat.cast_zero];positivity
      obtain ⟨hem,htm⟩ := (mem_J hd₀).mp hm
      have hce : d^2 ≤ ⌊c*p⌋₊ := by
        rw [sq]
        exact (Nat.mul_le_mul_left d (by omega : d ≤ m)).trans (band_mem.mp htm).2
      have hp₀ : 5000000≤p := (show 5000000 ≤ 10^13 by decide).trans
        ((Nat.le_mul_of_pos_right _ (pow_pos A.positive 6)).trans A.size)
      have hd₁ : (d:ℝ)^2 ≤ 5*p :=
        (le_trans (by exact_mod_cast hce : (d:ℝ)^2 ≤ ⌊c*p⌋₊)
          (Nat.floor_le (by positivity))).trans
            (mul_le_mul_of_nonneg_right A.upper (by positivity))
      have hp₁ : (5000000:ℝ)≤p := by exact_mod_cast hp₀
      have hd₂ : 1000*(d:ℝ) ≤ p :=
        le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity) (by nlinarith)
      have hs := (mem_Ico.mp hm).1.trans (mem_Ico.mp hm).2.le
      rw [J,Nat.card_Ico,Nat.cast_sub hs]
      have hl := lower_end hb hd₀ (le_max_right (d+δ) (lower b p d))
      have hu : (lower c p d:ℝ) ≤ c*p/d+1 := by
        unfold lower
        rw [Nat.cast_succ]
        apply add_le_add_left (Nat.cast_div_le.trans
          (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity))) _
      apply le_trans (sub_le_sub hu hl)
      field_simp
      linarith only [hd₂,mul_le_mul_of_nonneg_right A.ratio (Nat.cast_nonneg p),
        mul_le_mul_of_nonneg_right A.lower (Nat.cast_nonneg p),mul_pos hb (show 0<(p:ℝ) by positivity)]
    apply le_trans _ (show |g d|^2 * ((26*b/100)*p/d) ≤ (26*b/100)*p*(|g d|^2/d)
      by apply le_of_eq; ring)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (norm_sum_le ..).trans ?_
    simpa [norm_mul] using hcard
  rw [row_zero (Or.inl hd),norm_zero]
  positivity

private theorem row_off (A : Parameters b c p K h) (hde : d < e) (he : e ≤ d+K) (g : ℕ → ℝ) :
    ‖corr (Ioc 0 ⌊c*p⌋₊) (row b c h p K δ g) d e‖ ≤
      (b/16 * p / K) * (|g d|^2/d + |g e|^2/e) := by
  have hK := A.positive
  have hb := A.hb
  by_cases hd : 30*K < d
  case neg =>
    rw [row_zero (Or.inl hd),norm_zero]
    positivity
  have hkd : K ≤ d := by omega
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
    (0:ℝ) ≤ b/16 * p / K))
  apply le_of_eq
  ring


private theorem normalize {S : ℂ} {b D : ℝ} {p K : ℕ} {F G T : ℝ}
    (hb : 0 < b) (hD : 0 ≤ D) (hp : 0 < p)
    (hf : F*G ≤ 19/100*T^4)
    (hs : ‖S‖^2 ≤ b*p/(3*K)*F*(D*p*G)) :
    ‖S / (p:ℂ)‖^2 ≤ (19/300)*b*D*(T^4/K) := by
  rw [norm_div, Complex.norm_natCast, div_pow]
  apply (div_le_div_of_nonneg_right hs (by positivity)).trans
  rw [show b*p/(3*K)*F*(D*p*G)/(p:ℝ)^2 = b*D/(3*K)*(F*G) by
    field_simp]
  exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans (le_of_eq (by ring))

private theorem tri_bound (A : Parameters b c p K h) (δ : ℕ) {f g : ℕ → ℝ}
    (hf : moment ⌊c*p⌋₊ f * moment ⌊c*p⌋₊ g ≤ 19/100 * budget c p ^ 4) :
    ‖tri b c h p K δ f g‖^2 ≤ b^2/40 * (budget c p^4/K) := by
  have hc := A.hc
  have hl := A.hb
  have hk := A.positive
  have hb := budget_pos c p
  apply le_trans (b:= 19/300*b*(26*b/100+2*(b/16)) * (budget c p^4/K))
  · apply normalize A.hb (by positivity) A.hp hf
    apply block hk (by positivity)
    · intro j _
      rw [add_mul,mul_assoc 2]
      exact gram (row b c h p K δ g) (fun d => |g d|^2/d) hk (S_card hk)
        (by positivity) (fun _ _ => by positivity)
        (fun _ _ => row_diag A g)
        (fun _ hd _ he hde => row_off A hde (S_gap hk hd he) g)
    intro j m hz
    by_contra! h
    apply hz
    apply sum_eq_zero
    intro d hd
    have hz' := mem_Ico.mp (S_subset hk hd)
    obtain ⟨hd,hj⟩ := mem_filter.mp hd
    have hd' := (mem_Ioc.mp hd).1
    unfold row
    apply ite_eq_right
    rintro ⟨hk',hm⟩
    obtain ⟨h₁,h₂⟩ := (mem_J hd').mp hm
    obtain ⟨hlo,hhi⟩ := band_mem.mp h₂
    have hj' : 30≤j := hj ▸ (Nat.le_div_iff_mul_le hk).mpr hk'.le
    have hu : (j:ℝ)*K*m ≤ 5*(b*p)/4 := by
      apply le_trans (by exact_mod_cast (Nat.mul_le_mul_right m hz'.1).trans hhi :
        (j:ℝ)*K*m ≤ ⌊c*p⌋₊)
      exact (Nat.floor_le (by positivity)).trans (by
        linarith only [mul_le_mul_of_nonneg_right A.ratio (Nat.cast_nonneg p)])
    have hlow : b*p ≤ ((j:ℝ)+1)*K*m := by
      refine (Nat.lt_floor_add_one _).le.trans ?_
      exact_mod_cast hlo.trans_le (Nat.mul_le_mul_right m (by
        rw [add_mul,one_mul];exact hz'.2.le : d≤(j+1)*K))
    exact (h hj' hu).not_ge hlow
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [sq_nonneg b]

theorem wave_small (A : Parameters b c p K h)
    (hb' : 150 ≤ budget c p) (hl : budget c p^4 / K ≤ 6 / 10^8) :
    ‖wave b c h p Λ‖ ≤ 79*b / 10^6 := by
  have hb := A.hb
  have hcut := A.cut.trans (Nat.floor_mono
    (mul_le_mul_of_nonneg_right A.ordered.le (Nat.cast_nonneg p)))
  have hk := A.positive
  have hN : 0<⌊c*p⌋₊ := (Nat.mul_pos (by decide) hk).trans_le hcut
  have h₀ : (b/16) * budget c p^2 / K ≤ b/10^7 := by
    rw [mul_div_assoc]
    have hl' := (div_le_div_of_nonneg_right (pow_le_pow_right₀ (budget_one c p)
      (by decide : 2≤4)) (Nat.cast_nonneg (α:=ℝ) K)).trans hl
    linarith only [mul_le_mul_of_nonneg_left hl' hb.le,hb]
  have h₁ := (light A).1.trans h₀
  have h₂ := (light A).2.trans h₀
  have hp : (30*K)^6≤p := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_right _ (by decide : 30^6≤10^13)).trans A.size
  have hu : (30*K)^6≤⌊c*p⌋₊ := Nat.le_floor (le_trans (by exact_mod_cast hp)
    (le_mul_of_one_le_left (by positivity) (A.lower.trans A.ordered.le)))
  have hfg : moment ⌊c*p⌋₊ (longMu (30*K)) * moment ⌊c*p⌋₊ (high (30*K) Λ) ≤
      19/100 * budget c p^4 := by
    apply (mul_le_mul (Moments.mu (by positivity) hu hb')
      (Moments.high_log _ hN hb') (moment_nonneg ..) (by positivity)).trans
    linarith only [show 0≤budget c p^4 by positivity]
  have hs : b^2/40 * (budget c p^4/K) ≤ (39*b/10^6)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg b),sq_nonneg b]
  have h₃ := le_of_sq_le_sq ((tri_bound A 0 hfg).trans hs) (by positivity)
  rw [mul_comm] at hfg
  have h₄ := le_of_sq_le_sq ((tri_bound A 1 hfg).trans hs) (by positivity)
  rw [wave_split c h A.cut,wave_mul,wave_mul,wave_mul,split_tri _ _ _ _ K _ _
      (fun _ hn => longMu_zero hn) (fun _ hn => high_zero _ hn)]
  refine ((norm_add_le ..).trans (add_le_add (norm_sub_le ..) (norm_add_le ..))).trans ?_
  linarith only [h₁,h₂,h₃,h₄,hb]

end A211384Tight
