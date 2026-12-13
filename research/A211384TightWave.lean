import A211384TightBilinear
import A211384TightMoments

/-!
# Vaughan's identity with harmonic weights and a shifted section

Cut the shorter variable at √p/400³. On the far side use correlation
blocks of length 400K. On the near side retain the two restricted
harmonic moments. An interval of bounded ratio saves two logarithms
in their product.
-/

noncomputable section
namespace A211384Tight
open A211384Box A211384Vaughan Finset ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.zeta
set_option maxHeartbeats 2800000
set_option maxRecDepth 4000

variable {b c : ℝ} {p K d e L R N δ j : ℕ} {h : ℝ}

private theorem light (A : Parameters b c p K h) :
    ‖bilinear b c h p (smallMu (12000*K)) log‖ ≤ (b/16) * budget c p ^ 2 / (↑(K/180000):ℝ) ∧
    ‖bilinear b c h p (smallPair (12000*K)) ζ‖ ≤ (b/16) * budget c p ^ 2 / (↑(K/180000):ℝ) := by
  have hb := A.hb
  have hK : 0<K/180000 := by have := A.long;omega
  constructor
  · apply rows_le A.hp hK (by positivity)
    intro d hd hne
    have hd₀ := (mem_Ioc.mp hd).1
    have hd' : d ≤ (12000*K)^2 := by
      apply le_trans _ (Nat.le_self_pow (by decide : 2 ≠ 0) (12000*K))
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
  apply rows_le A.hp hK (by positivity)
  intro d hd hne
  obtain ⟨hd₀,hd₁⟩ := mem_Ioc.mp hd
  have hd' : d ≤ (12000*K)^2 := le_of_not_gt fun h => hne (smallPair_zero h)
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

variable {Y : ℕ}

private theorem row_diag (A : Parameters b c p Y h) (g : ℕ → ℝ) :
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
      have hp₀ : 5000000≤p := (show 5000000 ≤ 10^11 by decide).trans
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

private theorem row_off (A : Parameters b c p Y h) (hY : Y≤K) (hde : d < e) (he : e ≤ d+K) (g : ℕ → ℝ)
    (hg : ∀ e m, g e ≠ 0 → m ∈ J b c p δ e → (e:ℝ)^2*K^6 ≤ 5*p*(Y:ℝ)^6) :
    ‖corr (Ioc 0 ⌊c*p⌋₊) (row b c h p K δ g) d e‖ ≤
      (b/16 * p / K) * (|g d|^2/d + |g e|^2/e) := by
  have hK := A.positive.trans_le hY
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
  by_cases hge : g e = 0
  · rw [hge,abs_zero,mul_zero,zero_mul]
    positivity
  have hep := hg e m hge (mem_inter.mp hm).2
  rw [J,J,Ico_inter_Ico]
  refine (mul_le_mul_of_nonneg_left
    (long_row A hY hkd hde he hep
      (le_max_of_le_left (le_max_right _ _)) (min_le_left _ _)) (by positivity)).trans ?_
  have hw := weight_pair hd' hde (he.trans (Nat.add_le_add_left hkd d)) (g d) (g e)
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (by positivity :
    (0:ℝ) ≤ b/16 * p / K))
  apply le_of_eq
  ring


private theorem normalize {S : ℂ} {b D : ℝ} {p K : ℕ} {F G T : ℝ}
    (hb : 0 < b) (hD : 0 ≤ D) (hp : 0 < p)
    (hf : F*G ≤ T)
    (hs : ‖S‖^2 ≤ b*p/(3*K)*F*(D*p*G)) :
    ‖S / (p:ℂ)‖^2 ≤ (1/3)*b*D*(T/K) := by
  rw [norm_div, Complex.norm_natCast, div_pow]
  apply (div_le_div_of_nonneg_right hs (by positivity)).trans
  rw [show b*p/(3*K)*F*(D*p*G)/(p:ℝ)^2 = b*D/(3*K)*(F*G) by
    field_simp]
  exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans (le_of_eq (by ring))

private theorem tri_bound (A : Parameters b c p Y h) (hY : Y≤K) (δ : ℕ) {f g : ℕ → ℝ}
    {T : ℝ} (hT : 0≤T)
    (hf : moment ⌊c*p⌋₊ f * moment ⌊c*p⌋₊ g ≤ T)
    (hg : ∀ e m, g e ≠ 0 → m ∈ J b c p δ e → (e:ℝ)^2*K^6 ≤ 5*p*(Y:ℝ)^6) :
    ‖tri b c h p K δ f g‖^2 ≤ (13/100*b^2) * (T/K) := by
  have hc := A.hc
  have hl := A.hb
  have hk := A.positive.trans_le hY
  have hb := budget_pos c p
  apply le_trans (b:= 1/3*b*(26*b/100+2*(b/16)) * (T/K))
  · apply normalize A.hb (by positivity) A.hp hf
    apply block hk (by positivity)
    · intro j _
      rw [add_mul,mul_assoc 2]
      exact gram (row b c h p K δ g) (fun d => |g d|^2/d) hk (S_card hk)
        (by positivity) (fun _ _ => by positivity)
        (fun _ _ => row_diag A g)
        (fun _ hd _ he hde => row_off A hY hde (S_gap hk hd he) g hg)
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

private def clip (l r : ℕ) (f : ℕ → ℝ) (k : ℕ) := if k ∈ Ioc l r then f k else 0

private def cap (l : ℕ) (f : ℕ → ℝ) (k : ℕ) := if k ≤ l then f k else 0

private theorem clip_le (l r n : ℕ) (f : ℕ → ℝ) :
    moment n (clip l r f) ≤ ∑ i ∈ Ioc l r, |f i|^2/i := by
  unfold moment clip
  simp only [apply_ite abs,abs_zero,ite_pow,zero_pow (by decide : 2 ≠ 0),ite_div,
    zero_div,←sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.mp hi).2)
    (fun _ _ _ => by positivity)

private theorem cap_le (l n : ℕ) (f : ℕ → ℝ) :
    moment n (cap l f) ≤ moment n f := by
  apply sum_le_sum
  intro i _
  unfold cap
  split
  · exact le_rfl
  rw [abs_zero,zero_pow (by decide : 2≠0), zero_div]
  positivity

private theorem triangle_split {l r s : ℕ} (A : Parameters b c p K h) (δ : ℕ)
    (f g : ℕ → ℝ) (hg : ∀ n ≤ 12000*K, g n = 0)
    (hr : ⌊c*p⌋₊ ≤ r^2) (hs : ⌊c*p⌋₊≤s*l) :
    tri b c h p (400*K) δ f g =
      tri b c h p (400*K) δ f (cap l g) +
      tri b c h p K δ (clip (p/r) s f) (clip l r g) := by
  rw [regroup,regroup,regroup,←sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hd' := (mem_Ioc.mp hd).1
  by_cases ht : m ∈ J b c p δ d
  case neg => simp [row,ht]
  obtain ⟨h₀,h₁⟩ := (mem_J hd').mp ht
  obtain ⟨h₂,h₃⟩ := band_mem.mp h₁
  have h₄ : d ≤ r := by
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (Nat.zero_le _)
    rw [sq]
    exact (Nat.mul_le_mul_left d (by omega : d ≤ m)).trans (h₃.trans hr)
  by_cases hl : d ≤ l
  · simp [row,clip,cap,hl,not_lt.mpr hl]
  have h₅ : m ≤ s := by
    apply Nat.le_of_mul_le_mul_left _ hd'
    exact h₃.trans (hs.trans (by rw [mul_comm];gcongr;omega))
  have h₆ : p/r < m := by
    apply (Nat.div_lt_iff_lt_mul (hd'.trans_le h₄)).mpr
    have hb : p ≤ ⌊b*p⌋₊ :=
      Nat.le_floor (le_mul_of_one_le_left (by positivity) A.lower)
    exact (hb.trans_lt h₂).trans_le (by rw [mul_comm];gcongr)
  have he₁ : m ∈ Ioc (p/r) s := mem_Ioc.mpr ⟨h₆,h₅⟩
  have he₂ : d ∈ Ioc l r := mem_Ioc.mpr ⟨by omega,h₄⟩
  by_cases hk : 12000*K < d
  · simp [row,cap,clip,he₁,he₂,hl,ht,show 30*(400*K)<d by omega,
      show 30*K<d by omega]
  simp [row,cap,clip,he₁,he₂,hl,ht,hg _ (by omega : d ≤ 12000*K)]


private theorem near_sizes (A : Parameters b c p K h) :
    ∃ l r s : ℕ, ⌊c*p⌋₊ ≤ r^2 ∧ ⌊c*p⌋₊ ≤ s*l ∧
      (12000*K)^2 ≤ p/r ∧ p/r ≤ s ∧ (12000*K)^2 ≤ l ∧
      l ≤ r ∧ l^2*400^6 ≤ 5*p ∧
      (r:ℝ)≤10^9*l ∧ (s:ℝ)≤10^10*(↑(p/r):ℝ) ∧
      r^2≤10*p ∧ s^2≤10^18*p := by
  let q := Nat.sqrt p
  let r := 3*q
  let l := q/400^3
  let s := 400000000*q
  have hk := A.long
  have hk₀ := A.positive
  have hq : q^2≤p := Nat.le_sqrt'.mp le_rfl
  have hq₀ : 10^14 ≤ q := by
    have hk₁ : K^2≤p := (Nat.pow_le_pow_right hk₀ (by decide : 2≤6)).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0<10^11)).trans A.size)
    exact hk.trans (Nat.le_sqrt'.mpr hk₁)
  have hq₁ : p < (q+1)^2 := Nat.lt_succ_sqrt' _
  have hq₂ : 100*p ≤ 101*q^2 := by nlinarith
  have hq₃ : q ≤ 65000000*l := by unfold l;omega
  have hq₄ : l*400^3≤q := Nat.div_mul_le_self ..
  have hq₅ : q ≤ 4*(p/r) := by
    have h₁ : q^2 ≤ 3*q*(p/r+1) :=
      hq.trans (Nat.lt_mul_div_succ p (show 0<r by unfold r;omega)).le
    have h₂ : q ≤ 3*(p/r+1) := Nat.le_of_mul_le_mul_left
      (by rwa [←sq,←mul_assoc,mul_comm q 3]) (by omega : 0<q)
    omega
  have hq₆ : 10^5*K^3 ≤ q := by
    rw [Nat.le_sqrt']
    rw [mul_pow,←pow_mul,←pow_mul]
    exact (Nat.mul_le_mul_right _ (by decide : 10^10≤10^11)).trans A.size
  have hq₇ : 65000000*(12000*K)^2 ≤ q := by
    apply le_trans _ hq₆
    rw [mul_pow,←mul_assoc,show 3=1+2 by rfl,pow_add,pow_one,←mul_assoc]
    have hw := le_trans (by decide : 65000000*12000^2 ≤ 10^5*10^14) (Nat.mul_le_mul_left _ hk)
    exact Nat.mul_le_mul_right _ hw
  have hp₀ : ⌊c*p⌋₊ ≤ 5*p := Nat.floor_le_of_le (by
    push_cast;exact mul_le_mul_of_nonneg_right A.upper (by positivity))
  have hq₈ : p ≤ s*r := by
    unfold r s
    linarith only [hq₂,show 0≤q^2 by positivity]
  refine ⟨l,r,s,hp₀.trans ?_,hp₀.trans ?_,by omega,?_,by omega,?_,?_,?_,?_,?_,?_⟩
  · unfold r
    linarith only [hq₂,show 0≤q^2 by positivity]
  · unfold s
    nlinarith only [hq₂,Nat.mul_le_mul_left q hq₃]
  · exact Nat.div_le_of_le_mul ((mul_comm s r) ▸ hq₈)
  · unfold r;omega
  · have hh := Nat.pow_le_pow_left hq₄ 2
    rw [mul_pow,←pow_mul] at hh
    exact (hh.trans hq).trans (Nat.le_mul_of_pos_left _ (by decide))
  · exact_mod_cast (by unfold r;omega : r ≤ 10^9*l)
  · exact_mod_cast (by unfold s;omega : s ≤ 10^10*(p/r))
  · unfold r
    nlinarith
  · unfold s
    nlinarith


private theorem range_moments {l r : ℕ} (A : Parameters b c p K h)
    (ht : 215 ≤ budget c p)
    (hl : (12000*K)^2 ≤ l) (hr : l≤r)
    (h₁ : (r:ℝ)≤10^10*l) (h₂ : r^2≤10^18*p) :
    moment ⌊c*p⌋₊ (clip l r (longMu (12000*K))) ≤ 5 * budget c p ∧
    moment ⌊c*p⌋₊ (clip l r (high (12000*K) Λ)) ≤ 17 * budget c p := by
  have hk := A.long
  have hk' := A.positive
  have hp := A.hp
  have hU : 0<12000*K := by omega
  have hU₀ : 10^12 ≤ r := by
    have h₀ := Nat.le_self_pow (by decide : 2≠0) (12000*K)
    omega
  have hl₀ := (pow_pos hU _).trans_le hl
  have hr₀ := hl₀.trans_le hr
  have h₀ : Real.log r-Real.log l ≤ 24 := by
    have h := Real.log_le_log (by positivity) h₁
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_ten_eq] at h
    push_cast at h
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have hp₀ : Real.log p ≤ budget c p := by
    apply log_le_budget _ hp
    exact (Nat.le_floor (le_mul_of_one_le_left (by positivity) (A.lower.trans A.ordered.le))).trans
      (Nat.le_succ _)
  have h₃ : Real.log r ≤ 3/5 * budget c p := by
    have h := Real.log_le_log (by positivity : 0<(r:ℝ)^2)
      (by exact_mod_cast h₂ : (r:ℝ)^2≤10^18*p)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_ten_eq] at h
    push_cast at h
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have h₄ : Real.log (↑(12000*K):ℝ) ≤ 1/5 * budget c p := by
    have h₅ : (12000*K)^5≤p := by
      rw [mul_pow]
      apply le_trans _ A.size
      rw [show (6:ℕ)=1+5 by rfl,pow_add,pow_one,←mul_assoc]
      gcongr
      omega
    have h := Real.log_le_log (by positivity : 0<(↑(12000*K):ℝ)^5)
      (by exact_mod_cast h₅ : (↑(12000*K):ℝ)^5≤p)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith
  constructor
  · apply ((clip_le ..).trans (Moments.interval_mu hU hl hr)).trans
    have h₅ := mul_le_mul h₀ (add_le_add_right h₄ 1)
      (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hU))) (by norm_num)
    linarith
  apply ((clip_le ..).trans (Moments.interval_log _ hl₀ hr hU₀)).trans
  have h₅ := mul_le_mul_of_nonneg_left (add_le_add_left h₀ (3:ℝ))
    (Real.log_nonneg (by exact_mod_cast hr₀ : (1:ℝ) ≤ r))
  linarith

private theorem far_bound (A : Parameters b c p K h) (δ : ℕ)
    (hl : budget c p^4 / K ≤ 21 / 10^6)
    {l : ℕ} (hl' : l^2*400^6 ≤ 5*p) {f g : ℕ → ℝ}
    (hf : moment ⌊c*p⌋₊ f * moment ⌊c*p⌋₊ g ≤ 221/1000 * budget c p ^ 4) :
    ‖tri b c h p (400*K) δ f (cap l g)‖ ≤ 39*b/10^6 := by
  have hb := A.hb
  have hk := A.positive
  have hf' := (mul_le_mul_of_nonneg_left (cap_le l _ g) (moment_nonneg _ f)).trans hf
  have hg : ∀ e m, cap l g e ≠ 0 → m ∈ J b c p δ e →
      (e:ℝ)^2*(↑(400*K):ℝ)^6 ≤ 5*p*(K:ℝ)^6 := by
    intro e m he _
    have he' : e≤l := by
      by_contra h
      exact he (ite_eq_right h)
    have h := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he' 2)).trans hl'
    exact_mod_cast (show e^2*(400*K)^6 ≤ 5*p*K^6 by rw [mul_pow,←mul_assoc];gcongr)
  apply le_of_sq_le_sq _ (by positivity)
  apply (tri_bound A (by omega : K≤400*K) δ (by positivity) hf' hg).trans
  rw [Nat.cast_mul,Nat.cast_ofNat,show 221/1000 * budget c p ^ 4 / (400*(K:ℝ)) =
      221/400000*(budget c p ^ 4 / K) by ring]
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg b),sq_nonneg b]

private theorem near_bound (A : Parameters b c p K h) (δ : ℕ)
    (hl : budget c p^2 / K ≤ 4 / 10^10)
    {f g : ℕ → ℝ}
    (hf : moment ⌊c*p⌋₊ f * moment ⌊c*p⌋₊ g ≤ 85 * budget c p ^ 2) :
    ‖tri b c h p K δ f g‖ ≤ 67*b/10^6 := by
  have hb := A.hb
  have hg : ∀ e m, g e ≠ 0 → m ∈ J b c p δ e →
      (e:ℝ)^2*(K:ℝ)^6 ≤ 5*p*(K:ℝ)^6 := by
    intro e m _ hm
    by_cases he' : 0<e
    · obtain ⟨hem,htm⟩ := (mem_J he').mp hm
      have hce : e^2 ≤ ⌊c*p⌋₊ := by
        rw [sq]
        exact (Nat.mul_le_mul_left e (by omega : e ≤ m)).trans (band_mem.mp htm).2
      have hc₀ := A.hc
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans _ (mul_le_mul_of_nonneg_right A.upper (Nat.cast_nonneg p))
      exact le_trans (by exact_mod_cast hce) (Nat.floor_le (by positivity))
    rw [show e=0 by omega,Nat.cast_zero,zero_pow (by decide : 2≠0),zero_mul]
    positivity
  apply le_of_sq_le_sq _ (by positivity)
  apply (tri_bound A le_rfl δ (by positivity) hf hg).trans
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg b),sq_nonneg b]

theorem wave_small (A : Parameters b c p K h) (hb' : 215 ≤ budget c p)
    (hl : budget c p^4 / K ≤ 21 / 10^6)
    (hl' : budget c p^2 / K ≤ 4 / 10^10) :
    ‖wave b c h p Λ‖ ≤ 225*b / 10^6 := by
  have hb := A.hb
  have ht := A.long
  have hcut := A.cut.trans (Nat.floor_mono
    (mul_le_mul_of_nonneg_right A.ordered.le (Nat.cast_nonneg p)))
  have hk := A.positive
  have hN : 10^12≤⌊c*p⌋₊ := by omega
  have h₀ : (b/16) * budget c p^2 / (↑(K/180000):ℝ) ≤ 5*b/10^6 := by
    have h₀ : 0<K/180000 := by omega
    have h₁ : (K:ℝ)≤181000*(↑(K/180000):ℝ) :=
      by exact_mod_cast (show K≤181000*(K/180000) by omega)
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hl'
    linarith only [mul_le_mul_of_nonneg_left hl' hb.le,mul_le_mul_of_nonneg_left h₁ hb.le,
      mul_nonneg hb.le (Nat.cast_nonneg (α:=ℝ) (K/180000))]
  have h₁ := (light A).1.trans h₀
  have h₂ := (light A).2.trans h₀
  have hp : (12000*K)^5≤p := by
    rw [mul_pow]
    apply le_trans _ A.size
    rw [show (6:ℕ)=1+5 by rfl,pow_add,pow_one,←mul_assoc]
    gcongr
    omega
  have hu : (12000*K)^5≤⌊c*p⌋₊ := Nat.le_floor (le_trans (by exact_mod_cast hp)
    (le_mul_of_one_le_left (by positivity) (A.lower.trans A.ordered.le)))
  have hfg : moment ⌊c*p⌋₊ (longMu (12000*K)) * moment ⌊c*p⌋₊ (high (12000*K) Λ) ≤
      221/1000 * budget c p^4 := by
    apply (mul_le_mul (Moments.mu (by positivity) hu (by linarith))
      (Moments.high_log _ hN (by linarith)) (moment_nonneg ..) (by positivity)).trans
    linarith only [show 0≤budget c p^4 by positivity]
  obtain ⟨l,r,s,hr,hs,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆,h₁₇,h₁₈⟩ := near_sizes A
  have hm := range_moments A hb' h₁₀ h₁₁ h₁₆ h₁₈
  have hn := range_moments A hb' h₁₂ h₁₃
    (h₁₅.trans (by gcongr <;> norm_num)) (h₁₇.trans (Nat.mul_le_mul_right p (by decide : 10≤10^18)))
  have hb₀ := budget_pos c p
  have hnear₁ := near_bound A 0 hl' ((mul_le_mul hm.1 hn.2 (moment_nonneg ..)
    (by positivity)).trans (le_of_eq (by ring)))
  have hnear₂ := near_bound A 1 hl' ((mul_le_mul hm.2 hn.1 (moment_nonneg ..)
    (by positivity)).trans (le_of_eq (by ring)))
  have hfar₁ := far_bound A 0 hl h₁₄ hfg
  rw [mul_comm] at hfg
  have hfar₂ := far_bound A 1 hl h₁₄ hfg
  have h₃ := (norm_add_le ..).trans (add_le_add hfar₁ hnear₁)
  have h₄ := (norm_add_le ..).trans (add_le_add hfar₂ hnear₂)
  rw [wave_split c h A.cut,wave_mul,wave_mul,wave_mul,split_tri _ _ _ _ (400*K) _ _
      (fun _ hn => longMu_zero (by omega)) (fun _ hn => high_zero _ (by omega)),
    triangle_split A 0 _ _ (fun _ hn => high_zero _ hn) hr hs,
    triangle_split A 1 _ _ (fun _ hn => longMu_zero hn) hr hs]
  refine ((norm_add_le ..).trans (add_le_add (norm_sub_le ..) (norm_add_le ..))).trans ?_
  linarith only [h₁,h₂,h₃,h₄,hb]

end A211384Tight
