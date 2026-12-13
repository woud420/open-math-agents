import A211384ShiftTransfer

/-!
# Shrinking arcs for translated phases

Adapt A211384BoxFejer to the frequency sum with numerator M.
-/
noncomputable section
namespace A211384Shift
open Filter Topology Finset Complex A211384Box

def fracAt (M t : ℕ) : ℝ := (M % t : ℕ) / (t : ℝ)

theorem E_fracAt {M t : ℕ} (ht : 0 < t) : E (fracAt M t) = E ((M:ℝ)/t) := by
  have hd : (M:ℝ)/t = fracAt M t + ((M/t : ℕ) : ℝ) := by
    unfold fracAt
    field_simp
    exact_mod_cast (Nat.mod_add_div M t).symm
  rw [hd, E_add, E_nat, mul_one]

def corr (M : ℕ) (b c a : ℝ) (h : ℤ) (p : ℕ) : ℂ :=
  ∑ t ∈ primes b c p, (weight p t : ℂ) * E (h*(fracAt M t-a))

def kernelAt (M : ℕ) (b c a : ℝ) (N p : ℕ) : ℝ :=
  ∑ t ∈ primes b c p, weight p t * kernel N (fracAt M t-a)

theorem kernelAt_expand (M : ℕ) (b c a : ℝ) (N p : ℕ) :
    (kernelAt M b c a N p : ℂ) =
      ∑ i ∈ range N, ∑ j ∈ range N, corr M b c a (i-j) p := by
  unfold kernelAt corr
  simp only [ofReal_sum,ofReal_mul,kernel_expand,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem corr_norm {M : ℕ} {b c : ℝ} (hb : 0 < b) (a : ℝ) (h : ℤ) (p : ℕ) :
    ‖corr M b c a h p‖ = ‖waveAt b c p M h‖ := by
  have he : corr M b c a h p = waveAt b c p M h * E (-(h*a)) := by
    unfold corr waveAt
    rw [sum_mul]
    apply sum_congr rfl
    intro t ht
    rw [mul_assoc, mul_sub, sub_eq_add_neg, E_add, E_period (fracAt M t),
      E_fracAt (prime_mem hb ht).1.pos, ← E_period]
  rw [he, norm_mul, norm_E, mul_one]

theorem mass_x {b c : ℝ} (hb : 0 < b) (hc : b < c) :
    Tendsto (fun p : ℕ => W (b*x p) (c*x p) p / x p) atTop (𝓝 (c-b)) := by
  have ht : Tendsto (fun p : ℕ => x p*p) atTop atTop :=
    tendsto_atTop_mono' atTop (by
      filter_upwards [x_pos] with p hp
      exact Nat.le_mul_of_pos_left p hp) tendsto_id
  apply ((mass hb hc).comp ht).congr
  intro p
  simp only [Function.comp_apply, W, primes, weight, sum_div, div_div,
    Nat.cast_mul, ← mul_assoc, mul_comm (p:ℝ) (x p:ℝ)]

theorem kernel_bound {M : ℕ} {b c a : ℝ} {p N : ℕ} {B : ℝ} (hb : 0 < b) (hB : 0 ≤ B)
    (hh : ∀ h : ℤ, h ≠ 0 → |h| ≤ N → ‖waveAt b c p M h‖ ≤ B) :
    |kernelAt M b c a N p - N * W b c p| ≤ (N:ℝ)^2 * B := by
  have hdiag :
      (∑ i ∈ range N, ∑ j ∈ range N, if i=j then (W b c p : ℂ) else 0) =
        (N:ℂ) * W b c p := by
    simp only [sum_ite_eq, mem_range]
    rw [sum_congr rfl (g:=fun _ => (W b c p:ℂ)) (fun i hi => ite_eq_left (mem_range.mp hi))]
    simp
  have hterm (i : ℕ) (hi : i ∈ range N) (j : ℕ) (hj : j ∈ range N) :
      ‖corr M b c a (i-j) p - (if i=j then (W b c p:ℂ) else 0)‖ ≤ B := by
    by_cases he : i = j
    · subst j
      simpa [corr, W] using hB
    rw [ite_eq_right he, sub_zero, corr_norm hb]
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    exact hh _ (by omega) (abs_le.mpr ⟨by omega,by omega⟩)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_sub, ofReal_mul,
    ofReal_natCast, kernelAt_expand, ← hdiag, ← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _i ∈ range N, ∑ _j ∈ range N, B := by
      apply sum_le_sum
      intro i hi
      rw [← sum_sub_distrib]
      exact (norm_sum_le ..).trans (sum_le_sum (hterm i hi))
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; ring

private theorem outside {x a r q : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hq : 1 ≤ q) (hr : 0 < r) (ha : r < a) (hb : a+r < 1)
    (hm : x ∉ Set.Ioo ((a-r)/q) ((a+r)/q)) :
    r/q ≤ ‖E (x-a/q) - 1‖ := by
  have hq' : 0 < q := by linarith
  let n := round (x-a/q)
  have h : r/q ≤ |x-a/q-n| := by
    rcases lt_trichotomy n 0 with hn|hn|hn
    · have hn' : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have h₁ : (a+r)/q ≤ 1 := (div_le_one hq').mpr (by linarith)
      rw [add_div] at h₁
      exact le_trans (by linarith [hx.1]) (le_abs_self _)
    · rw [hn,Int.cast_zero,sub_zero]
      apply le_of_not_gt
      intro he
      obtain ⟨h₁,h₂⟩ := abs_lt.mp he
      apply hm
      rw [Set.mem_Ioo,sub_div,add_div]
      constructor <;> linarith
    · have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have h₁ := div_le_div_of_nonneg_right ha.le hq'.le
      exact le_trans (by linarith [hx.2]) (neg_le_abs _)
  apply le_trans _ (E_separation _)
  exact h.trans (le_mul_of_one_le_left (abs_nonneg _) (by norm_num))

private theorem tail_scaled {x a r q : ℝ} {A N : ℕ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hq : 1 ≤ q) (hr : 0 < r) (ha : r < a) (hb : a+r < 1)
    (hm : x ∉ Set.Ioo ((a-r)/q) ((a+r)/q))
    (hA : 16/r^2 ≤ (A:ℝ)) (hN : (N:ℝ) = A * q^2) :
    kernel N (x-a/q) ≤ N/4 := by
  have hq' : 0 < q := by linarith
  apply (tail_bound (by positivity) (outside hx hq hr ha hb hm) N).trans
  rw [hN]
  calc
    _ = (16/r^2) * q^2 / 4 := by field_simp; ring
    _ ≤ _ := by gcongr


theorem hit_finite {M : ℕ} {a r q b c B : ℝ} {A N p : ℕ}
    (hb : 0 < b) (hq : 1 ≤ q) (hr : 0 < r) (ha : r < a) (hu : a+r < 1)
    (hA : 16/r^2 ≤ (A:ℝ)) (hN : (N:ℝ) = A * q^2) (hn : 0 < N)
    (hB : 0 ≤ B) (hW : 4*N*B < W b c p)
    (hh : ∀ h : ℤ, h ≠ 0 → |h| ≤ N → ‖waveAt b c p M h‖ ≤ B) :
    ∃ t ∈ primes b c p, (a-r)/q < fracAt M t ∧ fracAt M t < (a+r)/q := by
  by_contra! hmiss
  have hi : kernelAt M b c (a/q) N p ≤ N/4 * W b c p := by
    unfold kernelAt W
    rw [mul_sum]
    apply sum_le_sum
    intro t ht
    have ht' := (prime_mem hb ht).1
    have hpos : (0 : ℝ) < t := by exact_mod_cast ht'.pos
    have hw : 0 ≤ weight p t :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast ht'.one_le)) (Nat.cast_nonneg p)
    have hfrac : fracAt M t ∈ Set.Icc (0:ℝ) 1 := by
      unfold fracAt
      exact ⟨by positivity, le_of_lt ((div_lt_one hpos).mpr (by exact_mod_cast Nat.mod_lt M ht'.pos))⟩
    have hnot : fracAt M t ∉ Set.Ioo ((a-r)/q) ((a+r)/q) :=
      fun hx => (hmiss t ht hx.1).not_gt hx.2
    rw [mul_comm ((N:ℝ)/4)]
    exact mul_le_mul_of_nonneg_left (tail_scaled hfrac hq hr ha hu hnot hA hN) hw
  have he := (abs_le.mp (kernel_bound (a:=a/q) hb hB hh)).1
  have hn' : (0:ℝ) < N := by positivity
  have h₀ := mul_lt_mul_of_pos_left hW hn'
  linarith [show 0 ≤ (N:ℝ)^2 * B by positivity]

theorem hit_translated {b c l u : ℝ} (hb : 0 < b) (hc : b < c)
    (hl : 0 < l) (hu : l < u) (hu' : u < 1) :
    ∀ᶠ p : ℕ in atTop, ∀ M : ℕ, M ≤ p^2 → p^2 ≤ M+2*p → ∃ t ∈ primes (b*x p) (c*x p) p,
      l/(x p:ℝ)^2 < fracAt M t ∧ fracAt M t < u/(x p:ℝ)^2 := by
  let a := (l+u)/2
  let r := (u-l)/2
  have hr : 0 < r := by unfold r; linarith
  have ha : r < a := by unfold a r; linarith
  have he : a+r = u := by unfold a r; ring
  have he' : a-r = l := by unfold a r; ring
  obtain ⟨A,hA⟩ := exists_nat_gt (16/r^2)
  have hA' : 0 < A := by exact_mod_cast (show (0:ℝ) < A from lt_trans (by positivity) hA)
  let ε := (c-b)/(8*A)
  have hε : 0 < ε := div_pos (sub_pos.mpr hc) (by positivity)
  have hε' : 4*A*ε = (c-b)/2 := by unfold ε; field_simp; ring
  filter_upwards [x_pos, transfer (A:=A) hb hc hε,
    (mass_x hb hc).eventually_const_lt (show (c-b)/2 < c-b by linarith)] with p hk hh hw M hM hM'
  let N := A * x p ^ 4
  have hk' : (0:ℝ) < x p := by positivity
  have hN : (N:ℝ) = A * ((x p:ℝ)^2)^2 := by unfold N; push_cast; ring
  have hW : 4*(N:ℝ)*(ε/(x p:ℝ)^3) < W (b*x p) (c*x p) p := by
    calc
      _ = (4*A*ε)*(x p:ℝ) := by rw [hN]; field_simp
      _ < _ := by rw [hε']; exact (lt_div_iff₀ hk').mp hw
  rw [← he, ← he']
  apply hit_finite (mul_pos hb hk') (one_le_pow₀ (by exact_mod_cast hk : (1:ℝ) ≤ x p))
    hr ha (by rwa [he]) hA.le hN (by unfold N; positivity) (by positivity) hW
  intro h hne hlt
  rw [le_div_iff₀ (by positivity),mul_comm]
  apply hh M hM hM' h hne
  unfold N at hlt
  push_cast at hlt
  exact hlt

end A211384Shift
