import A211384WidePrimeDeep

/-!
# A common index for all small divisors

The gcd of n and lcm(1,...,R) contains every divisor of n at most
R. Its logarithm has average at most 4 log R over any interval
of p consecutive positive integers, provided R≤p. The harmonic
Mangoldt estimate is adapted from A211384Single.
-/

namespace A211384Wide
open Filter Finset ArithmeticFunction
set_option maxHeartbeats 1800000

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


def smoothPart (n R : ℕ) := n.gcd (Nat.lcmUpto R)

theorem smooth_pos (n R : ℕ) : 0<smoothPart n R :=
  Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos _)

theorem smooth_log {n R : ℕ} (hn : 0<n) (hR : 0<R) :
    Real.log (smoothPart n R) ≤ ∑ d∈early n R, vonMangoldt d := by
  rw [←vonMangoldt_sum]
  let T := (smoothPart n R).divisors.filter IsPrimePow
  have h₀ : T ⊆ early n R := by
    intro d hd
    obtain ⟨hd,hp⟩ := mem_filter.mp hd
    have h := (Nat.mem_divisors.mp hd).1
    have h₁ := h.trans (Nat.gcd_dvd_left n (Nat.lcmUpto R))
    have h₂ := h.trans (Nat.gcd_dvd_right n (Nat.lcmUpto R))
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos h₁ hn,?_⟩,h₁⟩
    obtain ⟨q,j,hq,hj,rfl⟩ := (isPrimePow_nat_iff _).mp hp
    rw [hq.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _),
      Nat.factorization_lcmUpto _ hq] at h₂
    exact Nat.pow_le_of_le_log (by omega) h₂
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun d => vonMangoldt d)
    h₀ (fun _ _ _ => vonMangoldt_nonneg))
  exact (sum_subset (filter_subset IsPrimePow _) fun d hd h =>
    vonMangoldt_eq_zero_iff.mpr (fun hp => h (mem_filter.mpr ⟨hd,hp⟩))).ge

theorem smooth_total {b p R : ℕ} (hb : 0<b) (hR : 0<R) (hp : R≤p) :
    ∑ n∈Ico b (b+p), Real.log (smoothPart n R) ≤ 4*p*Real.log R := by
  apply le_trans (sum_le_sum (fun n hn => smooth_log
    (R:=R) (hb.trans_le (mem_Ico.mp hn).1) hR))
  unfold early
  simp_rw [sum_filter]
  rw [sum_comm]
  apply le_trans (b:=(2*p)*∑ d∈Ioc 0 R, vonMangoldt d / (d:ℝ))
  · rw [mul_sum]
    apply sum_le_sum
    intro d hd
    obtain ⟨hd,h₀⟩ := mem_Ioc.mp hd
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    have h₁ := multiple_count (p:=p) hb hd
    have h₂ : (d:ℝ)≤p := by exact_mod_cast h₀.trans hp
    have h₃ : 1≤(p:ℝ)/d := (one_le_div (by positivity)).mpr h₂
    have h₄ : (#{n∈Ico b (b+p) | d∣n}:ℝ)≤2*p/d := by
      rw [mul_div_assoc];linarith
    rw [←mul_div_assoc,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right h₄ vonMangoldt_nonneg
  exact (mul_le_mul_of_nonneg_left (mangoldt_log _ hR)
    (by positivity : 0≤(2:ℝ)*p)).trans_eq (by ring)

#print axioms smooth_total
end A211384Wide
