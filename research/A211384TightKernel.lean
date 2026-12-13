import A211384BoxFejer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A finite arc test using a tent of Fourier coefficients

Write P for the polynomial with triangular coefficients rising to N and
back to zero. Multiplication by 1−z gives coefficients ±1. Outside our
arc the squared modulus of this second polynomial dominates d²|P|². Its
diagonal cost is only 2N versus at least d²2N³/3 for the first polynomial.
-/

noncomputable section
namespace A211384Tight.Kernel
open A211384Box Finset Complex
open scoped ComplexConjugate
set_option maxHeartbeats 1500000

variable {N : ℕ} {B : ℝ} {s : Finset ℕ} {x w : ℕ → ℝ}

private def poly (n : ℕ) (a : ℕ → ℝ) (y : ℝ) : ℂ :=
  ∑ i ∈ range n, (a i:ℂ) * E y ^ i

private def energy (s : Finset ℕ) (w x : ℕ → ℝ) (n : ℕ) (a : ℕ → ℝ) :=
  ∑ t ∈ s, w t * ‖poly n a (x t)‖^2

private def coef (s : Finset ℕ) (w x : ℕ → ℝ) (h : ℤ) : ℂ :=
  ∑ t ∈ s, (w t:ℂ) * E (h*x t)

private theorem energy_expand (s : Finset ℕ) (w x : ℕ → ℝ) (n : ℕ) (a : ℕ → ℝ) :
    (energy s w x n a:ℂ) =
      ∑ i ∈ range n, ∑ j ∈ range n, (a i:ℂ)*a j * coef s w x (i-j) := by
  simp only [energy,coef,poly,ofReal_sum,ofReal_mul,ofReal_pow,←mul_conj',map_sum,
    map_mul,conj_ofReal,sum_mul,mul_sum]
  conv => rhs; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro t _
  rw [E_pow, E_pow, E_conj]
  push_cast
  rw [sub_mul,sub_eq_add_neg, E_add]
  ring

private theorem estimate (a : ℕ → ℝ) (hB : 0≤B)
    (hh : ∀ h : ℤ, h ≠ 0 → |h| ≤ N → ‖coef s w x h‖ ≤ B) :
    |energy s w x N a - (∑ i ∈ range N, (a i)^2) * ∑ t ∈ s, w t| ≤
      (∑ i ∈ range N, |a i|)^2 * B := by
  let W := ∑ t ∈ s, w t
  have hdiag :
      (∑ i ∈ range N, ∑ j ∈ range N, (a i:ℂ)*a j * (if i=j then (W:ℂ) else 0)) =
        ((∑ i ∈ range N, (a i)^2):ℝ) * (W:ℂ) := by
    conv => rhs; lhs; rw [ofReal_sum]
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    simp only [mul_ite,mul_zero,sum_ite_eq,ite_eq_left hi,ofReal_mul,sq]
  have hterm (i : ℕ) (hi : i ∈ range N) (j : ℕ) (hj : j ∈ range N) :
      ‖coef s w x (i-j) - (if i=j then (W:ℂ) else 0)‖ ≤ B := by
    by_cases he : i = j
    · subst j
      simpa [coef,W] using hB
    rw [ite_eq_right he, sub_zero]
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    exact hh _ (by omega) (abs_le.mpr ⟨by omega,by omega⟩)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_sub, ofReal_mul,
    energy_expand, ← hdiag, ← sum_sub_distrib, sq, sum_mul, sum_mul]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i hi
  rw [← sum_sub_distrib,mul_sum,sum_mul]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro j hj
  rw [←mul_sub,norm_mul,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hterm i hi j hj) (by positivity)

private def tent (n i : ℕ) : ℝ := if i<n then (i:ℝ)+1 else 2*n-1-i

private def slope (n i : ℕ) : ℝ := if i<n then 1 else -1

private theorem tent_mul (hN : 0<N) (y : ℝ) :
    poly (2*N) (slope N) y = (1-E y)*poly (2*N) (tent N) y := by
  let f := fun i : ℕ => (↑(if i=0 then 0 else tent N (i-1)):ℂ) * E y^i
  have hs := sum_range_sub f (2*N)
  have h₁ : f (2*N)=0 := by
    have hn : ¬ 2*N-1<N := by omega
    have h₀ : 2*N≠0 := by omega
    unfold f tent
    rw [ite_eq_right h₀,ite_eq_right hn,Nat.cast_sub (by omega : 1≤2*N)]
    push_cast
    ring
  have h₂ : f 0=0 := by simp [f]
  have hf (i : ℕ) : slope N i - tent N i =
      -(if i=0 then 0 else tent N (i-1)) := by
    by_cases hi : i=0
    · simp [hi,tent,slope,hN]
    have he : (↑(i-1):ℝ)=(i:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one]
    unfold slope tent
    rw [ite_eq_right hi,he]
    split_ifs <;> try ring1
    all_goals have h : i=N := by omega
    all_goals rw [h]; ring
  rw [h₁,h₂,sub_zero] at hs
  rw [← sub_eq_zero,← hs,poly,poly,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [show slope N i = -(if i=0 then 0 else tent N (i-1)) + tent N i by
    linarith only [hf i]]
  simp only [f,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,pow_succ,ofReal_add,ofReal_neg]
  ring

private theorem tent_mass (N : ℕ) :
    (∑ i ∈ range (2*N), |tent N i|) = (N:ℝ)^2 ∧
      2*(N:ℝ)^3/3 ≤ ∑ i ∈ range (2*N), tent N i^2 := by
  have h (i : ℕ) (hi : i∈range (2*N)) : 0≤tent N i := by
    unfold tent
    split
    · positivity
    have hh : (i:ℝ)+1 ≤ 2*N := by exact_mod_cast (mem_range.mp hi)
    linarith
  have he : (∑ i ∈ range (2*N), tent N i) = (N:ℝ)^2 := by
    rw [two_mul,sum_range_add,←sum_add_distrib]
    have hu : (∑ i ∈ range N, (tent N i + tent N (N+i))) = ∑ _ ∈ range N, (N:ℝ) := by
      apply sum_congr rfl
      intro i hi
      rw [tent,tent,ite_eq_left (mem_range.mp hi),ite_eq_right (by omega : ¬N+i<N)]
      push_cast
      ring
    simp [hu,sq]
  refine ⟨(sum_congr rfl (fun i hi => abs_of_nonneg (h i hi))).trans he,?_⟩
  have hsq : 3 * (∑ i ∈ range N, ((i:ℝ)+1)^2 + ∑ i ∈ range N, (i:ℝ)^2) =
      2*(N:ℝ)^3+N := by
    clear h he
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ (f:=fun i => (i:ℝ)^2), Nat.cast_succ]
      linear_combination ih
  rw [two_mul N,sum_range_add]
  have h₁ : (∑ i ∈ range N, tent N i^2) = ∑ i ∈ range N, ((i:ℝ)+1)^2 :=
    sum_congr rfl (fun i hi => by rw [tent,ite_eq_left (mem_range.mp hi)])
  have h₂ : (∑ i ∈ range N, tent N (N+i)^2) = ∑ i ∈ range N, (i:ℝ)^2 := by
    rw [←sum_range_reflect (fun i => (i:ℝ)^2)]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [tent,ite_eq_right (by omega : ¬N+i<N),Nat.cast_sub (by omega : i ≤ N-1),
      Nat.cast_sub (by omega : 1≤N)]
    push_cast
    ring
  rw [h₁,h₂]
  linarith [Nat.cast_nonneg (α:=ℝ) N]

private theorem separation (x : ℝ) {r : ℝ} (hr : 0<r) (hr' : r≤1/100)
    (h : r ≤ |x-round x|) : 6*r≤‖E x-1‖ := by
  by_cases hh : 1/50 ≤ |x-round x|
  · exact (by linarith : 6*r≤4*|x-round x|).trans (E_separation x)
  have he : E (x-round x) = E x := by
    have hint : E (round x) = 1 := by
      apply exp_eq_one_iff.mpr
      exact ⟨round x, by simp⟩
    have := E_add (x-round x) (round x)
    rwa [sub_add_cancel, hint, mul_one, eq_comm] at this
  rw [←he,E_sub_norm]
  let z := Real.pi * (x-round x)
  have hz : |z|=Real.pi*|x-round x| := by unfold z;rw [abs_mul,abs_of_pos Real.pi_pos]
  have hpi : 61/20 ≤ Real.pi := by
    have hh := Real.sin_le (by positivity : 0 ≤ Real.pi/8)
    rw [Real.sin_pi_div_eight] at hh
    have h₁ : Real.sqrt 2 ≤ 1415/1000 :=
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    have h₂ : 61/80 ≤ Real.sqrt (2-Real.sqrt 2) :=
      (Real.le_sqrt (by norm_num) (by linarith)).mpr (by norm_num;linarith)
    linarith
  have hl : 61/20*r ≤ |z| := by
    rw [hz]
    exact mul_le_mul hpi h hr.le Real.pi_pos.le
  have hu : |z|≤1/10 := by
    rw [hz]
    exact (mul_le_mul Real.pi_le_four
      (not_le.mp hh).le (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hs : Real.sin |z| ≤ |Real.sin z| := by
    rcases le_total 0 z with ht|ht
    · rw [abs_of_nonneg ht]
      exact le_abs_self _
    rw [abs_of_nonpos ht,Real.sin_neg]
    exact neg_le_abs _
  have hc : |z|^3 ≤ (1/10)^2 * |z| := by rw [pow_succ];gcongr
  change 6*r ≤ 2*|Real.sin z|
  linarith only [hr,hl,hc,(Real.sin_ge_sub_cube (abs_nonneg z)).trans hs]

private theorem slope_mass (N : ℕ) :
    (∑ i ∈ range (2*N), |slope N i|) = 2*(N:ℝ) ∧
      (∑ i ∈ range (2*N), slope N i^2) = 2*(N:ℝ) := by
  have h₁ (i : ℕ) : |slope N i|=1 := by unfold slope;split <;> norm_num
  have h₂ (i : ℕ) : slope N i^2=1 := by unfold slope;split <;> norm_num
  simp [h₁,h₂]

private theorem close (hN : 0<N) (hB : 0≤B) {r : ℝ} (hr : 0<r) (hr' : r≤1/100)
    (hw : ∀ t ∈ s, 0≤w t)
    (hh : ∀ h : ℤ, h ≠ 0 → |h| ≤ ↑(2*N:ℕ) → ‖coef s w x h‖ ≤ B)
    (hm : (6*r)^2 * ((2*(N:ℝ)^3/3) * (∑ t ∈ s, w t) - ((N:ℝ)^2)^2*B) >
      2*(N:ℝ)*(∑ t ∈ s, w t) + (2*(N:ℝ))^2*B) :
    ∃ t ∈ s, |x t - round (x t)| < r := by
  by_contra! hmiss
  have hu : (6*r)^2 * energy s w x (2*N) (tent N) ≤ energy s w x (2*N) (slope N) := by
    unfold energy
    rw [mul_sum]
    apply sum_le_sum
    intro t ht
    rw [tent_mul hN,norm_mul,mul_pow ‖_‖,norm_sub_rev,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hw t ht)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (by positivity)
      (separation _ hr hr' (hmiss t ht)) _
  have h₁ := (abs_le.mp (estimate (tent N) hB hh)).1
  have h₂ := (abs_le.mp (estimate (slope N) hB hh)).2
  rw [(tent_mass N).1] at h₁
  rw [(slope_mass N).1,(slope_mass N).2] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (tent_mass N).2 (sum_nonneg hw)
  exact hm.not_ge ((mul_le_mul_of_nonneg_left (by linarith only [h₁,h₃])
    (by positivity : 0≤(6*r)^2)).trans (hu.trans (by linarith only [h₂])))

theorem hit {b c δ : ℝ} {p : ℕ} (hb : 0<b) (hw : b/14≤W b c p)
    (hh : ∀ h : ℤ, h≠0 → |h|≤250 →
      ‖∑ t ∈ primes b c p, (weight p t : ℂ)*E ((h*δ)*phase p t)‖ ≤ 23*b/10^5) :
    ∃ t ∈ primes b c p, |δ*phase p t - round (δ*phase p t)| < 1/200 := by
  let x (t : ℕ) := δ*phase p t
  have h₁ (t) (ht : t ∈ primes b c p) : 0≤weight p t :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (prime_mem hb ht).1.one_le))
      (Nat.cast_nonneg p)
  have h₂ (h : ℤ) (hne : h≠0) (h' : |h|≤↑(2*125:ℕ)) :
      ‖coef (primes b c p) (weight p) x h‖ ≤ 23*b/10^5 := by
    simp only [coef,x,←mul_assoc]
    exact hh h hne (by norm_num at h';exact h')
  apply close (by decide : 0<125) (by positivity) (by norm_num) (by norm_num) h₁ h₂
  unfold W at hw
  push_cast
  linarith

end A211384Tight.Kernel
