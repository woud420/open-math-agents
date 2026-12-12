import A211384Fifty

/-!
# A bound of order n^(5/4) for logarithmic growth in A211384

The recurrence controls the logarithmic increase from the halfway term. The geometric Euler product bounds the
sum of inverse powers of all primes beyond 5 without a prime table.
-/

namespace A211384Quarter
open Finset Real

noncomputable def w (n : ℕ) := (n:ℝ) ^ (5/4:ℝ)

noncomputable def f : ℕ →* ℝ where
  toFun n := (w n)⁻¹
  map_one' := by simp [w]
  map_mul' := by
    intro a b
    simp only [w, Nat.cast_mul, Real.mul_rpow (by positivity : (0:ℝ) ≤ a)
      (by positivity : (0:ℝ) ≤ b), mul_inv]

private theorem nn (n : ℕ) : 0 ≤ f n := by change 0 ≤ (w n)⁻¹; unfold w; positivity

theorem w4 (n : ℕ) : w n ^ 4 = (n:ℝ)^5 := by
  rw [w,← Real.rpow_mul_natCast (by positivity)]
  norm_num

private theorem upper (n : ℕ) (hn : 0 < n) (x : ℝ)
    (hx : 0 < x) (h : 1 ≤ x^4*(n:ℝ)^5) : f n ≤ x := by
  change (w n)⁻¹ ≤ x
  have hpos : 0 < w n := by unfold w; positivity
  rw [inv_le_iff_one_le_mul₀ hpos]
  by_contra! ht
  have := pow_lt_pow_left₀ ht (by positivity) (by decide : 4 ≠ 0)
  rw [mul_pow,w4,one_pow] at this
  exact h.not_gt this

private theorem lower (n : ℕ) (hn : 0 < n) (x : ℝ)
    (h : x^4*(n:ℝ)^5 ≤ 1) : x ≤ f n := by
  change x ≤ (w n)⁻¹
  have hpos : 0 < w n := by unfold w; positivity
  rw [← one_div,le_div_iff₀ hpos]
  by_contra! ht
  have := pow_lt_pow_left₀ ht zero_le_one (by decide : 4 ≠ 0)
  rw [mul_pow,w4,one_pow] at this
  exact h.not_gt this

private theorem tail_step {n : ℕ} (hn : 1 ≤ n) :
    f (n+1) + 4*((n:ℝ)+1)*f (n+1) ≤ 4*n*f n := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 : 0 < w n := by unfold w; positivity
  have h1 : 0 < w (n+1) := by unfold w; positivity
  change (w (n+1))⁻¹ + 4*((n:ℝ)+1)*(w (n+1))⁻¹ ≤ 4*n*(w n)⁻¹
  rw [← one_mul (w (n+1))⁻¹,← mul_assoc,mul_one,← add_mul,← div_eq_mul_inv,← div_eq_mul_inv,
      div_le_div_iff₀ h1 h0]
  by_contra! ht
  have hu := pow_lt_pow_left₀ ht (by positivity) (by decide : 4 ≠ 0)
  rw [mul_pow,mul_pow,mul_pow,w4,w4,Nat.cast_add,Nat.cast_one] at hu
  have h := mul_nonneg (by positivity : 0 ≤ (n:ℝ)^4)
    (show 0 ≤ 160*(n:ℝ)^3 + 560*(n:ℝ)^2 + 655*(n:ℝ) + 256 by positivity)
  linarith

private theorem initial :
    (∑ i ∈ range 17, f i) + 4*16*f 16 ≤ 4611/1000 := by
  have h0 : f 0 = 0 := by change (w 0)⁻¹ = 0; norm_num [w]
  simp only [sum_range_succ,sum_range_zero,h0,map_one]
  linarith [
    upper 2 (by decide) (42045/100000) (by norm_num) (by norm_num),
    upper 3 (by decide) (25328/100000) (by norm_num) (by norm_num),
    upper 4 (by decide) (17678/100000) (by norm_num) (by norm_num),
    upper 5 (by decide) (13375/100000) (by norm_num) (by norm_num),
    upper 6 (by decide) (10650/100000) (by norm_num) (by norm_num),
    upper 7 (by decide) (8783/100000) (by norm_num) (by norm_num),
    upper 8 (by decide) (7433/100000) (by norm_num) (by norm_num),
    upper 9 (by decide) (6416/100000) (by norm_num) (by norm_num),
    upper 10 (by decide) (5624/100000) (by norm_num) (by norm_num),
    upper 11 (by decide) (4992/100000) (by norm_num) (by norm_num),
    upper 12 (by decide) (4478/100000) (by norm_num) (by norm_num),
    upper 13 (by decide) (4052/100000) (by norm_num) (by norm_num),
    upper 14 (by decide) (3693/100000) (by norm_num) (by norm_num),
    upper 15 (by decide) (3388/100000) (by norm_num) (by norm_num),
    upper 16 (by decide) (3125/100000) (by norm_num) (by norm_num)]

private theorem series : ∑' n, f n ≤ 4611/1000 := by
  have bound {n : ℕ} (hn : 16 ≤ n) :
      (∑ i ∈ range (n+1), f i) + 4*n*f n ≤ 4611/1000 := by
    induction n, hn using Nat.le_induction with
    | base => simpa using initial
    | succ n hn ih =>
      rw [sum_range_succ,Nat.cast_add,Nat.cast_one,add_assoc]
      exact (add_le_add_right (tail_step (n:=n) (by omega)) _).trans ih
  apply tsum_le_of_sum_range_le nn
  intro n
  have h := bound (n:=n+16) (by omega)
  have hh := sum_le_sum_of_subset_of_nonneg
    (range_mono (by omega : n ≤ n+16+1)) (f:=fun i => f i) (fun i _ _ => nn i)
  exact hh.trans ((le_add_of_nonneg_right (mul_nonneg (by positivity) (nn (n+16)))).trans h)

private theorem lt_one {p : ℕ} (hp : p.Prime) : f p < 1 := by
  change (w p)⁻¹ < 1
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hp.one_lt) (by norm_num))

private theorem geometric (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, (1-f p)⁻¹) ≤ 4611/1000 := by
  have hf : Summable (fun n => f n) := Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ) < 5/4)
  have he := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers (f:=f) hf S
  rw [filter_true_of_mem hS] at he
  rw [he]
  exact (Summable.tsum_subtype_le _ _ nn hf).trans series

theorem mass_tail (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 5 < p) :
    ∑ p ∈ S, f p ≤ 55/100 := by
  have hd : ∀ p ∈ insert 2 (insert 3 (insert 5 S)), Nat.Prime p := by
    intro p hp
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|rfl|h <;> first | decide | exact (hS _ h).1
  have h2 : 2 ∉ S := fun h => (by decide : ¬ 5 < 2) (hS _ h).2
  have h3 : 3 ∉ S := fun h => (by decide : ¬ 5 < 3) (hS _ h).2
  have h5 : 5 ∉ S := fun h => lt_irrefl _ (hS _ h).2
  have hg := geometric _ hd
  rw [prod_insert (by simp [h2]),prod_insert (by simp [h3]),prod_insert h5] at hg
  have gt (p : ℕ) (hp : p.Prime) : 0 < 1-f p := sub_pos.mpr (lt_one hp)
  have h := (inv_mul_le_iff₀ (gt 2 (by decide))).mp hg
  have h' := (inv_mul_le_iff₀ (gt 3 (by decide))).mp h
  have h'' := (inv_mul_le_iff₀ (gt 5 (by decide))).mp h'
  have ht : (∏ p ∈ S, (1 - f p)⁻¹) ≤ 1733/1000 := by
    have a := lower 2 (by decide) (42/100) (by norm_num)
    have b := lower 3 (by decide) (253/1000) (by norm_num)
    have c := lower 5 (by decide) (133/1000) (by norm_num)
    have e2 := gt 2 (by decide)
    have e3 := gt 3 (by decide)
    have e5 := gt 5 (by decide)
    refine h''.trans ?_
    calc
      _ ≤ (1-133/1000)*((1-253/1000)*((1-42/100)*((4611:ℝ)/1000))) := by gcongr
      _ ≤ _ := by norm_num
  have he : 1733/1000 ≤ Real.exp (55/100) := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [sum_range_succ,Nat.factorial]
  apply Real.exp_le_exp.mp
  rw [Real.exp_sum]
  refine le_trans ?_ (ht.trans he)
  apply prod_le_prod (by intros; positivity)
  intro p hp
  have hh := gt p (hS _ hp).1
  apply Real.le_log_iff_exp_le (inv_pos.mpr hh) |>.mp
  rw [Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos hh]


theorem mass5 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 < p) :
    ∑ p ∈ S, f p ≤ 684/1000 := by
  have h5 := upper 5 (by decide) (134/1000) (by norm_num) (by norm_num)
  have ht := mass_tail (S.erase 5) (by
    intro p hp
    obtain ⟨hne,hs⟩ := mem_erase.mp hp
    obtain ⟨hpr,hl⟩ := hS p hs
    obtain ⟨u,hu⟩ := hpr.odd_of_ne_two (by omega)
    exact ⟨hpr,by omega⟩)
  by_cases h : 5 ∈ S
  · rw [← add_sum_erase _ f h]; linarith
  · rw [erase_eq_of_notMem h] at ht; linarith

theorem mass3 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 2 < p) :
    ∑ p ∈ S, f p ≤ 938/1000 := by
  have h3 := upper 3 (by decide) (254/1000) (by norm_num) (by norm_num)
  have ht := mass5 (S.erase 3) (by
    intro p hp
    obtain ⟨hne,hs⟩ := mem_erase.mp hp
    obtain ⟨hpr,hl⟩ := hS p hs
    exact ⟨hpr,by omega⟩)
  by_cases h : 3 ∈ S
  · rw [← add_sum_erase _ f h]; linarith
  · rw [erase_eq_of_notMem h] at ht; linarith

theorem wm : Monotone w := fun i j h =>
  Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)

theorem div_w {p : ℕ} (hp : 0 < p) (n : ℕ) : w (n/p) ≤ f p * w n := by
  change w (n/p) ≤ (w p)⁻¹ * w n
  have h : 0 < w p := by unfold w; positivity
  rw [le_inv_mul_iff₀ h]
  have he : w p * w (n/p) = w (p*(n/p)) := by
    rw [w,w,w,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  rw [he]
  exact wm (Nat.mul_div_le ..)

theorem half_w (n : ℕ) : w (n/2) ≤ 421/1000 * w n :=
  (div_w (by decide : 0 < 2) n).trans (mul_le_mul_of_nonneg_right
    (upper 2 (by decide) _ (by norm_num) (by norm_num)) (by unfold w; positivity))

theorem big_w {n : ℕ} (hn : 50000 ≤ n) : 14*(n:ℝ) ≤ w n ∧ w (n-1)+10 ≤ w n := by
  have h : (50000:ℝ) ≤ n := by exact_mod_cast hn
  let root := fun m : ℕ => (m:ℝ) ^ (1/4:ℝ)
  have h14 : 14 ≤ root n := by
    by_contra! ht
    have he := pow_lt_pow_left₀ ht (by unfold root; positivity) (by decide : 4 ≠ 0)
    unfold root at he
    rw [← Real.rpow_mul_natCast (by positivity)] at he
    norm_num at he
    linarith
  have hw (m : ℕ) (hm : 0 < m) : w m = root m*m := by
    unfold w root
    rw [show (5/4:ℝ) = 1/4+1 by norm_num,Real.rpow_add_one (by positivity)]
  have hl : root (n-1) ≤ root n :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (Nat.sub_le n 1)) (by norm_num)
  rw [hw n (by omega),hw (n-1) (by omega)]
  have hh := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) (n-1))
  rw [Nat.cast_sub (by omega),Nat.cast_one] at hh ⊢
  exact ⟨mul_le_mul_of_nonneg_right h14 (by positivity), by linarith⟩


private theorem mass17short (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 13 < p) :
    ∑ p ∈ S, f p ≤ (29*(S.card:ℝ)+0)/1000 := by
  have hu : ∑ p ∈ S, f p ≤ ∑ _p ∈ S, (29:ℝ)/1000 := by
    refine sum_le_sum fun p h => ?_
    obtain ⟨hpr,hp⟩ := hS p h
    obtain ⟨u,hu⟩ := hpr.odd_of_ne_two (by omega)
    have hn : p ≠ 15 := fun h => (by decide : ¬Nat.Prime 15) (h ▸ hpr)
    have h17 := wm (by omega : 17 ≤ p)
    have h17' : 0 < w 17 := by unfold w; positivity
    have hf : f p ≤ f 17 := by
      change (w p)⁻¹ ≤ (w 17)⁻¹
      simpa only [one_div] using one_div_le_one_div_of_le h17' h17
    exact hf.trans
      (upper 17 (by decide) (29/1000) (by norm_num) (by norm_num))
  rw [sum_const,nsmul_eq_mul] at hu
  linarith

private theorem mass13short (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 11 < p) :
    ∑ p ∈ S, f p ≤ (29*(S.card:ℝ)+12)/1000 := by
  have h13 := upper 13 (by decide) (41/1000) (by norm_num) (by norm_num)
  have ht := mass17short (S.erase 13) (by
    intro p hp
    obtain ⟨hne,hs⟩ := mem_erase.mp hp
    obtain ⟨hpr,hl⟩ := hS p hs
    obtain ⟨u,hu⟩ := hpr.odd_of_ne_two (by omega)
    exact ⟨hpr,by omega⟩)
  by_cases h : 13 ∈ S
  · rw [← add_sum_erase _ f h]
    have hk : ((S.erase 13).card:ℝ)+1 = S.card := by exact_mod_cast card_erase_add_one h
    linarith
  · rw [erase_eq_of_notMem h] at ht; linarith

private theorem mass11short (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 7 < p) :
    ∑ p ∈ S, f p ≤ (29*(S.card:ℝ)+33)/1000 := by
  have h11 := upper 11 (by decide) (50/1000) (by norm_num) (by norm_num)
  have ht := mass13short (S.erase 11) (by
    intro p hp
    obtain ⟨hne,hs⟩ := mem_erase.mp hp
    obtain ⟨hpr,hl⟩ := hS p hs
    obtain ⟨u,hu⟩ := hpr.odd_of_ne_two (by omega)
    have hn : p ≠ 9 := fun h => (by decide : ¬Nat.Prime 9) (h ▸ hpr)
    exact ⟨hpr,by omega⟩)
  by_cases h : 11 ∈ S
  · rw [← add_sum_erase _ f h]
    have hk : ((S.erase 11).card:ℝ)+1 = S.card := by exact_mod_cast card_erase_add_one h
    linarith
  · rw [erase_eq_of_notMem h] at ht; linarith

private theorem mass7short (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 5 < p) :
    ∑ p ∈ S, f p ≤ (29*(S.card:ℝ)+92)/1000 := by
  have h7 := upper 7 (by decide) (88/1000) (by norm_num) (by norm_num)
  have ht := mass11short (S.erase 7) (by
    intro p hp
    obtain ⟨hne,hs⟩ := mem_erase.mp hp
    obtain ⟨hpr,hl⟩ := hS p hs
    obtain ⟨u,hu⟩ := hpr.odd_of_ne_two (by omega)
    exact ⟨hpr,by omega⟩)
  by_cases h : 7 ∈ S
  · rw [← add_sum_erase _ f h]
    have hk : ((S.erase 7).card:ℝ)+1 = S.card := by exact_mod_cast card_erase_add_one h
    linarith
  · rw [erase_eq_of_notMem h] at ht; linarith

private theorem mass5short (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 < p) :
    ∑ p ∈ S, f p ≤ (29*(S.card:ℝ)+197)/1000 := by
  have h5 := upper 5 (by decide) (134/1000) (by norm_num) (by norm_num)
  have ht := mass7short (S.erase 5) (by
    intro p hp
    obtain ⟨hne,hs⟩ := mem_erase.mp hp
    obtain ⟨hpr,hl⟩ := hS p hs
    obtain ⟨u,hu⟩ := hpr.odd_of_ne_two (by omega)
    exact ⟨hpr,by omega⟩)
  by_cases h : 5 ∈ S
  · rw [← add_sum_erase _ f h]
    have hk : ((S.erase 5).card:ℝ)+1 = S.card := by exact_mod_cast card_erase_add_one h
    linarith
  · rw [erase_eq_of_notMem h] at ht; linarith

private theorem mass3short (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 2 < p) :
    ∑ p ∈ S, f p ≤ (29*(S.card:ℝ)+422)/1000 := by
  have h3 := upper 3 (by decide) (254/1000) (by norm_num) (by norm_num)
  have ht := mass5short (S.erase 3) (by
    intro p hp
    obtain ⟨hne,hs⟩ := mem_erase.mp hp
    obtain ⟨hpr,hl⟩ := hS p hs
    obtain ⟨u,hu⟩ := hpr.odd_of_ne_two (by omega)
    exact ⟨hpr,by omega⟩)
  by_cases h : 3 ∈ S
  · rw [← add_sum_erase _ f h]
    have hk : ((S.erase 3).card:ℝ)+1 = S.card := by exact_mod_cast card_erase_add_one h
    linarith
  · rw [erase_eq_of_notMem h] at ht; linarith


open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Research (positive)
open A211384Prefix (increasing)

noncomputable def L (n : ℕ) := Real.log (a n : ℝ)
noncomputable def M (n : ℕ) := Real.log ((n.properDivisors.lcm a : ℕ) : ℝ)

private theorem lmono {i j : ℕ} (hi : 0 < i) (h : i ≤ j) : L i ≤ L j :=
  Real.log_le_log (by exact_mod_cast positive i hi) (by exact_mod_cast increasing.monotone h)

private theorem mpos {n : ℕ} : 0 < n.properDivisors.lcm a := by
  apply Nat.pos_of_ne_zero
  exact lcm_ne_zero_iff.mpr fun d hd => (positive _ (Nat.pos_of_mem_properDivisors hd)).ne'

private theorem card_small (s : Finset ℕ) {n : ℕ} (hn : 1000000 ≤ n)
    (hs : s ⊆ n.primeFactors) (hp : ∀ p ∈ s, 2 < p) :
    (s.card : ℝ)*70000 ≤ n := by
  have h : 3^s.card ≤ n := by
    rw [← prod_const]
    exact (prod_le_prod (by intros; omega : ∀ _ ∈ s, (0:ℕ) ≤ 3)
      (g:=fun p => p) hp).trans (Nat.le_of_dvd (by omega : 0 < n)
        ((prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd n)))
  have hstep {k : ℕ} (hk : 14 ≤ k) : k*70000 ≤ 3^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; linarith
  have hb : s.card * 70000 ≤ n := by
    by_cases hc : 14 ≤ s.card
    · exact (hstep hc).trans h
    · omega
  exact_mod_cast hb

private theorem card_short (s : Finset ℕ) {n : ℕ} (hn : 50000 ≤ n) (hu : n ≤ 1000000)
    (hs : s ⊆ n.primeFactors) (hp : ∀ p ∈ s, 2 < p) : (s.card:ℝ) ≤ 9 := by
  have hp' (p : ℕ) (h : p ∈ s.erase 3) : 5 ≤ p := by
    obtain ⟨hne,hm⟩ := mem_erase.mp h
    have hl := hp p hm
    obtain ⟨u,hu⟩ := (Nat.prime_of_mem_primeFactors (hs hm)).odd_of_ne_two (by omega)
    omega
  have h : 5^(s.erase 3).card ≤ n := by
    rw [← prod_const]
    exact (prod_le_prod (by intros; omega : ∀ _ ∈ s.erase 3, (0:ℕ) ≤ 5)
      (g:=fun p => p) hp').trans (Nat.le_of_dvd (by omega : 0 < n)
        ((prod_dvd_prod_of_subset _ _ _ ((erase_subset 3 s).trans hs)).trans
          (Nat.prod_primeFactors_dvd n)))
  have hb : (s.erase 3).card < 9 := by
    by_contra! ht
    have := Nat.pow_le_pow_right (by decide : 0 < 5) ht
    omega
  have hc : s.card ≤ 9 := by
    by_cases h3 : 3 ∈ s
    · have := card_erase_add_one h3
      omega
    · rw [erase_eq_of_notMem h3] at hb
      omega
  exact_mod_cast hc

/-- Charge the cofactor at the least prime once. For each of the
remaining primes only the increase over the common divisor is needed. -/
private theorem split_log {n h : ℕ} (hn : 0 < n) (hh : h.Prime) (hd : h ∣ n) :
    M n ≤ L (n/h) + ∑ p ∈ n.primeFactors.erase h, (L (n/p) - L (n/p/h)) := by
  let S := n.primeFactors.erase h
  let g := fun p => a (n/p) / a (n/p/h)
  have hbase := positive _ (Nat.div_pos (Nat.le_of_dvd hn hd) hh.pos)
  have split (p : ℕ) (hp : p ∈ S) : h ∣ n/p ∧ p ∣ n/h := by
    obtain ⟨hne,hu⟩ := mem_erase.mp hp
    obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp hu
    have ht := ((Nat.coprime_primes hpr hh).mpr hne).mul_dvd_of_dvd_of_dvd hpn hd
    exact ⟨Nat.dvd_div_of_mul_dvd ht,Nat.dvd_div_of_mul_dvd (by rwa [mul_comm])⟩
  have exact_g (p : ℕ) (hp : p ∈ S) : a (n/p) = a (n/p/h) * g p :=
    (Nat.mul_div_cancel' (term_dvd (Nat.div_dvd_of_dvd (split p hp).1))).symm
  have pp (p : ℕ) (hp : p ∈ S) : 0 < a (n/p/h) ∧ 0 < g p := by
    obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp (mem_erase.mp hp).2
    have hu := positive _ (Nat.div_pos (Nat.le_of_dvd hn hpn) hpr.pos)
    rw [exact_g p hp] at hu
    exact ⟨Nat.pos_of_mul_pos_right hu, Nat.pos_of_mul_pos_left hu⟩
  have hprod : 0 < ∏ p ∈ S, g p := prod_pos fun p hp => (pp p hp).2
  have hdiv : n.properDivisors.lcm a ∣ a (n/h)*(∏ p ∈ S, g p) := by
    refine A211384Prefix.lcm_dvd_of_cofactors (fun p hp => ?_) hn
    by_cases he : p = h
    · rw [he]; exact dvd_mul_right ..
    have hs : p ∈ S := mem_erase.mpr ⟨he,hp⟩
    rw [exact_g p hs]
    apply Nat.mul_dvd_mul _ (dvd_prod_of_mem g hs)
    apply term_dvd
    rw [Nat.div_div_eq_div_mul,mul_comm p h,← Nat.div_div_eq_div_mul]
    exact Nat.div_dvd_of_dvd (split p hs).2
  have hm : M n ≤ Real.log ((a (n/h)*(∏ p ∈ S, g p) : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast mpos (n:=n))
      (by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hbase hprod) hdiv)
  have hp' (p : ℕ) (hp : p ∈ S) : (g p : ℝ) ≠ 0 := by exact_mod_cast (pp p hp).2.ne'
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),Nat.cast_prod,
    Real.log_prod hp'] at hm
  refine hm.trans (add_le_add le_rfl (sum_le_sum fun p hp => ?_))
  have hh' := (pp p hp).1
  unfold L
  rw [exact_g p hp,Nat.cast_mul,Real.log_mul (by positivity) (hp' p hp)]
  linarith


private theorem all_log {n : ℕ} (hn : 0 < n) :
    M n ≤ ∑ p ∈ n.primeFactors, L (n/p) := by
  have hp' (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < a (n/p) := by
    obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp hp
    exact positive _ (Nat.div_pos (Nat.le_of_dvd hn hpn) hpr.pos)
  have hprod : 0 < ∏ p ∈ n.primeFactors, a (n/p) := prod_pos hp'
  have hdiv : n.properDivisors.lcm a ∣ ∏ p ∈ n.primeFactors, a (n/p) :=
    A211384Prefix.lcm_dvd_of_cofactors (fun p hp => dvd_prod_of_mem _ hp) hn
  have hm : M n ≤ Real.log ((∏ p ∈ n.primeFactors, a (n/p) : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast mpos (n:=n)) (by exact_mod_cast Nat.le_of_dvd hprod hdiv)
  rw [Nat.cast_prod,Real.log_prod (fun p hp => by exact_mod_cast (hp' p hp).ne')] at hm
  exact hm

def Good (n : ℕ) : Prop :=
  L n - L (n/2) ≤ w n/1000 + 9 ∧ L n ≤ 7/4 * (w n/1000) + 24

private theorem l_nonneg (n : ℕ) : 0 ≤ L n := Real.log_natCast_nonneg _
private theorem w_nonneg (n : ℕ) : 0 ≤ w n := by unfold w; positivity

private theorem weighted {n : ℕ} (hn : 50000 ≤ n) (S : Finset ℕ) (g : ℕ → ℝ)
    (hs : S ⊆ n.primeFactors) (hp : ∀ p ∈ S, 2 < p)
    {c b : ℝ} (hc : 0 ≤ c) (hcb : c*b ≤ 973/1000) (hb : (∑ p ∈ S, f p) ≤ b)
    (hb' : (S.card:ℝ) ≤ 9 → c*(∑ p ∈ S, f p) ≤ 684/1000)
    (hg : ∀ p ∈ S, g p ≤ c*(w (n/p)/1000)+24) :
    ∑ p ∈ S, g p ≤ w n/1000 := by
  have hw := (big_w hn).1
  have sum : ∑ p ∈ S, g p ≤ ∑ p ∈ S, (c * (f p * w n/1000) + 24) :=
    sum_le_sum fun p h => (hg p h).trans (by
      have ht := div_w (by have := hp p h; omega : 0 < p) n
      gcongr)
  rw [sum_add_distrib,← mul_sum,← sum_div,← sum_mul,sum_const,nsmul_eq_mul] at sum
  by_cases hs' : 1000000 ≤ n
  · have hcard := card_small S hs' hs hp
    have hu := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hb hc).trans hcb) (w_nonneg n)
    linarith
  have hcard := card_short S hn (by omega) hs hp
  have hu := mul_le_mul_of_nonneg_right (hb' hcard) (w_nonneg n)
  have hn' : (50000:ℝ) ≤ n := by exact_mod_cast hn
  linarith

private theorem mod_log {n : ℕ} (hn : 50000 ≤ n) (ih : ∀ i < n, Good i) :
    M n - L (n/2) ≤ w n/1000 := by
  have posn : 0 < n := by omega
  have small (p : ℕ) (hp : p ∈ n.primeFactors) : Good (n/p) :=
    ih _ (Nat.div_lt_self posn (Nat.prime_of_mem_primeFactors hp).one_lt)
  by_cases h2 : 2 ∣ n
  · let S := n.primeFactors.erase 2
    have hp (p : ℕ) (h : p ∈ S) : p.Prime ∧ 2 < p := by
      obtain ⟨hne,hs⟩ := mem_erase.mp h
      have hpr := Nat.prime_of_mem_primeFactors hs
      exact ⟨hpr,lt_of_le_of_ne hpr.two_le hne.symm⟩
    have H := split_log posn Nat.prime_two h2
    apply le_trans (sub_le_iff_le_add'.mpr H)
    apply weighted hn S _ (erase_subset ..) (fun p h => (hp p h).2)
      (by norm_num : (0:ℝ) ≤ 1) (by norm_num) (mass3 _ hp) (by intro hh; linarith [mass3short _ hp])
    intro p h
    have hu := (small p (mem_erase.mp h).2).1
    linarith
  by_cases h3 : 3 ∣ n
  · let S := n.primeFactors.erase 3
    have hp (p : ℕ) (h : p ∈ S) : p.Prime ∧ 3 < p := by
      obtain ⟨hne,hs⟩ := mem_erase.mp h
      obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hs
      have := hpr.two_le
      have hne' : p ≠ 2 := by rintro rfl; contradiction
      exact ⟨hpr,by omega⟩
    have H := split_log posn Nat.prime_three h3
    have H' := lmono (by omega : 0 < n/3) (by omega : n/3 ≤ n/2)
    refine le_trans (sub_le_iff_le_add'.mpr (H.trans (add_le_add H' le_rfl))) ?_
    apply weighted hn S _ (erase_subset ..) (fun p h => lt_trans (by decide) (hp p h).2)
      (by norm_num : (0:ℝ) ≤ 1421/1000) (by norm_num) (mass5 _ hp) (by intro hh; linarith [mass5short _ hp])
    intro p h
    have hp' := (hp p h).1
    have ha := (small p (mem_erase.mp h).2).1
    have hb := (ih (n/p/2) (lt_of_le_of_lt (Nat.div_le_self ..)
      (Nat.div_lt_self posn hp'.one_lt))).1
    have hc : L (n/p/2/2) ≤ L (n/p/3) := by
      by_cases hz : n/p/2/2 = 0
      · rw [hz, show L 0 = 0 by rw [L,show a 0 = 0 by decide]; simp]
        exact l_nonneg _
      exact lmono (Nat.pos_of_ne_zero hz) (by
        rw [Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_left (by decide) (by decide))
    have ht := half_w (n/p)
    linarith
  have hf (p : ℕ) (h : p ∈ n.primeFactors) (hne : p ≠ 5) : p.Prime ∧ 5 < p := by
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp h
    have hne2 : p ≠ 2 := by rintro rfl; contradiction
    have hne3 : p ≠ 3 := by rintro rfl; contradiction
    obtain ⟨u,hu⟩ := hpr.odd_of_ne_two hne2
    have := hpr.two_le
    exact ⟨hpr,by omega⟩
  by_cases h5 : 5 ∣ n
  · let S := n.primeFactors.erase 5
    have hp (p : ℕ) (h : p ∈ S) := hf p (mem_erase.mp h).2 (mem_erase.mp h).1
    have H := split_log posn (by decide : Nat.Prime 5) h5
    have H' := lmono (by omega : 0 < n/5) (by omega : n/5 ≤ n/2)
    refine le_trans (sub_le_iff_le_add'.mpr (H.trans (add_le_add H' le_rfl))) ?_
    apply weighted hn S _ (erase_subset ..) (fun p h => lt_trans (by decide) (hp p h).2)
      (by norm_num : (0:ℝ) ≤ 7/4) (by norm_num) (mass_tail _ hp) (by intro hh; linarith [mass7short _ hp])
    intro p h
    have hu := (small p (mem_erase.mp h).2).2
    have hl := l_nonneg (n/p/5)
    linarith
  have hp (p : ℕ) (h : p ∈ n.primeFactors) := hf p h (by rintro rfl; exact h5 (Nat.dvd_of_mem_primeFactors h))
  refine le_trans ((sub_le_self _ (l_nonneg _)).trans (all_log posn)) ?_
  apply weighted hn _ _ (Subset.refl _) (fun p h => lt_trans (by decide) (hp p h).2)
    (by norm_num : (0:ℝ) ≤ 7/4) (by norm_num) (mass_tail _ hp) (by intro hh; linarith [mass7short _ hp])
  intro p h
  have hu := (small p h).2
  linarith


private theorem le_w (u : ℕ) (x : ℝ) (h : x^4 ≤ (u:ℝ)^5 ∨ x ≤ 0) : x ≤ w u := by
  rcases h with h|h
  · by_contra! ht
    have hf := pow_lt_pow_left₀ ht (w_nonneg _) (by decide : 4 ≠ 0)
    rw [w4] at hf
    exact h.not_gt hf
  · exact h.trans (w_nonneg _)

private theorem start_window {n u v r k : ℕ} (hl : u ≤ n) (hu : n ≤ v) (hu' : 2 ≤ u)
    (hv : v ≤ 50000) (hr : 2^r ≤ A211384Fifty.lookup (u/2))
    (hk : A211384Fifty.lookup v ≤ 2^k) (hrk : r ≤ k)
    (hw : (700*((k:ℝ)-r)-9000)^4 ≤ (u:ℝ)^5 ∨ 700*((k:ℝ)-r)-9000 ≤ 0)
    (hw' : ((2800*(k:ℝ)-96000)/7)^4 ≤ (u:ℝ)^5 ∨ (2800*(k:ℝ)-96000)/7 ≤ 0) :
    Good n := by
  have h0 := le_w u _ hw
  have h1 := le_w u _ hw'
  rw [A211384Fifty.exact_lookup v (by omega) hv] at hk
  rw [A211384Fifty.exact_lookup (u/2) (by omega) (by omega)] at hr
  have ha : a n ≤ 2^k := (increasing.monotone hu).trans hk
  have hb : 2^r ≤ a (n/2) := hr.trans (increasing.monotone (by omega))
  have hlog : L n ≤ Real.log ((2:ℝ)^k) := Real.log_le_log
    (by exact_mod_cast positive _ (by omega : 0 < n)) (by exact_mod_cast ha)
  have hlog' : Real.log ((2:ℝ)^r) ≤ L (n/2) := Real.log_le_log
    (by positivity) (by exact_mod_cast hb)
  rw [Real.log_pow] at hlog hlog'
  have ht1 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) k)
  have ht2 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (sub_nonneg.mpr (by exact_mod_cast hrk : (r:ℝ) ≤ k))
  have hrk' : (r:ℝ) ≤ k := by exact_mod_cast hrk
  constructor <;> linarith [wm hl]

private theorem start {n : ℕ} (hn : 0 < n) (hu : n ≤ 50000) : Good n := by
  by_cases h : n = 1
  · subst n
    have h1 : L 1 = 0 := by rw [L,show a 1 = 1 by decide]; simp
    have h0 : L 0 = 0 := by rw [L,show a 0 = 0 by decide]; simp
    unfold Good
    rw [show 1/2 = (0:ℕ) by decide, h1, h0]
    constructor <;> linarith [w_nonneg 1]
  by_cases h0 : n ≤ 62
  · exact start_window (r:=0) (k:=12) (by omega : 2 ≤ n) h0 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by norm_num) (by norm_num)
  by_cases h1 : n ≤ 213
  · exact start_window (r:=8) (k:=21) (by omega : 63 ≤ n) h1 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by norm_num) (by norm_num)
  by_cases h2 : n ≤ 449
  · exact start_window (r:=15) (k:=29) (by omega : 214 ≤ n) h2 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by norm_num) (by norm_num)
  by_cases h3 : n ≤ 769
  · exact start_window (r:=21) (k:=36) (by omega : 450 ≤ n) h3 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by norm_num) (by norm_num)
  by_cases h4 : n ≤ 1259
  · exact start_window (r:=27) (k:=44) (by omega : 770 ≤ n) h4 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by norm_num) (by norm_num)
  by_cases h5 : n ≤ 2141
  · exact start_window (r:=32) (k:=53) (by omega : 1260 ≤ n) h5 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by norm_num) (by norm_num)
  by_cases h6 : n ≤ 4079
  · exact start_window (r:=40) (k:=70) (by omega : 2142 ≤ n) h6 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by norm_num) (by norm_num)
  by_cases h7 : n ≤ 12221
  · exact start_window (r:=52) (k:=111) (by omega : 4080 ≤ n) h7 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by norm_num) (by norm_num)
  exact start_window (r:=84) (k:=280) (by omega : 12222 ≤ n) hu (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by norm_num) (by norm_num)

/-- The previous term and the modulus can both contribute. The nine-unit
slack on the logarithmic modulus absorbs the sum even at a tiny step. -/
private theorem step_log {n : ℕ} (hn : 50000 ≤ n) (ih : ∀ i < n, Good i) :
    L n - L (n/2) ≤ w n/1000 + 9 := by
  let T := L (n/2) + w n/1000 + 9
  have hp := (ih (n-1) (by omega)).1
  have hl := lmono (by omega : 0 < (n-1)/2) (by omega : (n-1)/2 ≤ n/2)
  have hu : L (n-1) + 1/100 ≤ T := by
    unfold T
    linarith [(big_w hn).2]
  have hm : M n + 9 ≤ T := by unfold T; linarith [mod_log hn ih]
  have prev : (a (n-1) : ℝ) * (101/100) ≤ Real.exp T := by
    refine le_trans ?_ (Real.exp_le_exp.mpr hu)
    rw [Real.exp_add,L,Real.exp_log (by exact_mod_cast positive _ (by omega))]
    gcongr
    linarith [Real.add_one_le_exp (1/100)]
  have m : ((n.properDivisors.lcm a : ℕ) : ℝ) * 101 ≤ Real.exp T := by
    refine le_trans ?_ (Real.exp_le_exp.mpr hm)
    rw [Real.exp_add,M,Real.exp_log (by exact_mod_cast mpos (n:=n))]
    gcongr
    have hex := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 9) 4
    norm_num [sum_range_succ,Nat.factorial] at hex
    linarith
  have hstep : (a n:ℝ) ≤ (a (n-1) : ℝ) + ((n.properDivisors.lcm a : ℕ):ℝ) := by
    exact_mod_cast A211384Research.step_bound n (by omega)
  have hlt : L n ≤ T := (Real.log_le_iff_le_exp (by exact_mod_cast positive _ (by omega)
    : (0:ℝ) < a n)).mpr (by linarith)
  unfold T at hlt
  linarith

theorem growth (n : ℕ) : Good n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · subst n
      have ha : L 0 = 0 := by rw [L,show a 0 = 0 by decide]; simp
      unfold Good
      simp only [Nat.zero_div, ha]
      constructor <;> linarith [w_nonneg 0]
    by_cases hs : n ≤ 50000
    · exact start (by omega : 0 < n) hs
    have h0 := step_log (by omega : 50000 ≤ n) ih
    have ht := (ih (n/2) (by omega)).2
    have hn : (50000:ℝ) ≤ n := by exact_mod_cast (by omega : 50000 ≤ n)
    exact ⟨h0, by linarith [half_w n,(big_w (by omega : 50000 ≤ n)).1]⟩

theorem exponent_bound {n j : ℕ} (he : a n = 4^j) :
    (792*(j:ℝ)-14000)^4 ≤ (n:ℝ)^5 ∨ j ≤ 17 := by
  have hu := (growth n).2
  rw [L,he,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,
    show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at hu
  by_cases h : j ≤ 17
  · exact Or.inr h
  have hj : (18:ℝ) ≤ j := by exact_mod_cast (by omega : 18 ≤ j)
  left
  rw [← w4]
  apply pow_le_pow_left₀ (by linarith)
  linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) j)]

end A211384Quarter
