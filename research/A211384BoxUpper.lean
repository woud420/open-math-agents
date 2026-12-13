import A211384Super

/-!
# A subquadratic upper bound for log a(n)

At n the lcm of the proper divisor terms divides the product of the
terms at n/q for prime q dividing n. A geometric Euler-product bound
gives ∑ q^(-3/2) ≤ .99 over any finite set of primes. This leaves
room in the induction to cover each rounding step.

The summation and lcm arguments are adapted from A211384Quarter
and A211384Prefix, without any finite sequence certificate.
-/

noncomputable section
namespace A211384BoxUpper
open Finset Real SuperGrowth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

def w (n : ℕ) := (n:ℝ) ^ (3/2:ℝ)

def f : ℕ →* ℝ where
  toFun n := (w n)⁻¹
  map_one' := by simp [w]
  map_mul' := by
    intro a b
    simp only [w, Nat.cast_mul, Real.mul_rpow (by positivity : (0:ℝ) ≤ a)
      (by positivity : (0:ℝ) ≤ b), mul_inv]

private theorem nn (n : ℕ) : 0 ≤ f n := by change 0 ≤ (w n)⁻¹; unfold w; positivity

theorem w2 (n : ℕ) : w n ^ 2 = (n:ℝ)^3 := by
  rw [w,← Real.rpow_mul_natCast (by positivity)]
  norm_num

private theorem upper (n : ℕ) (hn : 0 < n) (x : ℝ)
    (hx : 0 < x) (h : 1 ≤ x^2*(n:ℝ)^3) : f n ≤ x := by
  change (w n)⁻¹ ≤ x
  have hpos : 0 < w n := by unfold w; positivity
  rw [inv_le_iff_one_le_mul₀ hpos]
  by_contra! ht
  have := pow_lt_pow_left₀ ht (by positivity) (by decide : 2 ≠ 0)
  rw [mul_pow,w2,one_pow] at this
  exact h.not_gt this

private theorem tail_step {n : ℕ} (hn : 1 ≤ n) :
    f (n+1) + 2*((n:ℝ)+1)*f (n+1) ≤ 2*n*f n := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 : 0 < w n := by unfold w; positivity
  have h1 : 0 < w (n+1) := by unfold w; positivity
  change (w (n+1))⁻¹ + 2*((n:ℝ)+1)*(w (n+1))⁻¹ ≤ 2*n*(w n)⁻¹
  rw [← one_mul (w (n+1))⁻¹,← mul_assoc,mul_one,← add_mul,← div_eq_mul_inv,← div_eq_mul_inv,
      div_le_div_iff₀ h1 h0]
  by_contra! ht
  have hu := pow_lt_pow_left₀ ht (by positivity) (by decide : 2 ≠ 0)
  rw [mul_pow,mul_pow,mul_pow,w2,w2,Nat.cast_add,Nat.cast_one] at hu
  linarith [show 0 ≤ 3*(n:ℝ)^3 + 4*(n:ℝ)^2 by positivity]

private theorem initial :
    (∑ i ∈ range 5, f i) + 2*4*f 4 ≤ 268/100 := by
  have h0 : f 0 = 0 := by change (w 0)⁻¹ = 0; norm_num [w]
  simp only [sum_range_succ,sum_range_zero,h0,map_one]
  linarith [
    upper 2 (by decide) (354/1000) (by norm_num) (by norm_num),
    upper 3 (by decide) (193/1000) (by norm_num) (by norm_num),
    upper 4 (by decide) (125/1000) (by norm_num) (by norm_num)]

private theorem series : ∑' n, f n ≤ 268/100 := by
  have bound {n : ℕ} (hn : 4 ≤ n) :
      (∑ i ∈ range (n+1), f i) + 2*n*f n ≤ 268/100 := by
    induction n, hn using Nat.le_induction with
    | base => simpa using initial
    | succ n hn ih =>
      rw [sum_range_succ,Nat.cast_add,Nat.cast_one,add_assoc]
      exact (add_le_add_right (tail_step (n:=n) (by omega)) _).trans ih
  apply tsum_le_of_sum_range_le nn
  intro n
  have h := bound (n:=n+4) (by omega)
  have hh := sum_le_sum_of_subset_of_nonneg
    (range_mono (by omega : n ≤ n+4+1)) (f:=fun i => f i) (fun i _ _ => nn i)
  exact hh.trans ((le_add_of_nonneg_right (mul_nonneg (by positivity) (nn (n+4)))).trans h)

theorem prime_mass (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∑ q ∈ S, f q ≤ 99/100 := by
  have hf : Summable (fun n => f n) := Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ) < 3/2)
  have he := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers (f:=f) hf S
  rw [filter_true_of_mem hS] at he
  have hgeom : (∏ p ∈ S, (1-f p)⁻¹) ≤ 268/100 := by
    rw [he]
    exact (Summable.tsum_subtype_le _ _ nn hf).trans series
  have hexp : 268/100 ≤ Real.exp (99/100) := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [sum_range_succ,Nat.factorial]
  apply Real.exp_le_exp.mp
  rw [Real.exp_sum]
  refine le_trans ?_ (hgeom.trans hexp)
  apply prod_le_prod₀ (by intros; positivity)
  intro p hp
  have hh : 0 < 1-f p := by
    change 0 < 1-(w p)⁻¹
    apply sub_pos.mpr
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast (hS p hp).one_lt) (by norm_num))
  apply Real.le_log_iff_exp_le (inv_pos.mpr hh) |>.mp
  rw [Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos hh]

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

theorem lcm_dvd_of_cofactors {n b : ℕ} (h : ∀ p ∈ n.primeFactors, a (n/p) ∣ b)
    (hn : 0 < n) : n.properDivisors.lcm a ∣ b := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨⟨c,hc⟩,hlt⟩ := Nat.mem_properDivisors.mp hd
  have hc1 : c ≠ 1 := by rintro rfl; simp_all
  obtain ⟨p, hpr, t, ht⟩ := Nat.exists_prime_and_dvd hc1
  have heq : n = (d*t)*p := by rw [hc, ht]; ac_rfl
  have hpm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr,heq ▸ dvd_mul_left _ _,hn.ne'⟩
  refine dvd_trans (term_dvd ?_) (h p hpm)
  rw [heq, Nat.mul_div_cancel _ hpr.pos]
  exact dvd_mul_right _ _


def L (n : ℕ) := Real.log (a n : ℝ)
def M (n : ℕ) := Real.log ((n.properDivisors.lcm a : ℕ) : ℝ)

theorem pos (n : ℕ) (hn : 0 < n) : 0 < a n := (Nat.zero_le _).trans_lt (increasing hn)

theorem Lmono {i j : ℕ} (hi : 0 < i) (h : i ≤ j) : L i ≤ L j :=
  Real.log_le_log (by exact_mod_cast pos i hi) (by exact_mod_cast increasing.monotone h)

theorem mpos {n : ℕ} : 0 < n.properDivisors.lcm a := by
  apply Nat.pos_of_ne_zero
  exact lcm_ne_zero_iff.mpr fun d hd => (pos _ (Nat.pos_of_mem_properDivisors hd)).ne'

private theorem all_log {n : ℕ} (hn : 0 < n) :
    M n ≤ ∑ p ∈ n.primeFactors, L (n/p) := by
  have hp' (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < a (n/p) := by
    obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp hp
    exact pos _ (Nat.div_pos (Nat.le_of_dvd hn hpn) hpr.pos)
  have hprod : 0 < ∏ p ∈ n.primeFactors, a (n/p) := prod_pos hp'
  have hdiv : n.properDivisors.lcm a ∣ ∏ p ∈ n.primeFactors, a (n/p) :=
    lcm_dvd_of_cofactors (fun p hp => dvd_prod_of_mem _ hp) hn
  have hm : M n ≤ Real.log ((∏ p ∈ n.primeFactors, a (n/p) : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast mpos (n:=n)) (by exact_mod_cast Nat.le_of_dvd hprod hdiv)
  rw [Nat.cast_prod,Real.log_prod (fun p hp => by exact_mod_cast (hp' p hp).ne')] at hm
  exact hm

theorem w_step {n : ℕ} (hn : 1 ≤ n) : w n + 1 ≤ w (n+1) := by
  have h₁ : 0 ≤ w n := by unfold w; positivity
  have h₂ : 0 ≤ w (n+1) := by unfold w; positivity
  apply (sq_le_sq₀ (by positivity) h₂).mp
  rw [add_sq,w2,w2,Nat.cast_add,Nat.cast_one]
  have hx : w n ≤ (n:ℝ)^2 := by
    rw [w, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  linarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]

theorem growth (n : ℕ) : L n ≤ 100 * w n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 3 ≤ n
    · have h₀ : 0 < n := by omega
      have h₁ : 1 ≤ w n := Real.one_le_rpow (by exact_mod_cast h₀) (by norm_num)
      have h₂ : L (n-1) + Real.log 2 ≤ 100 * w n := by
        have hs := w_step (n:=n-1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at hs
        linarith [ih (n-1) (by omega), Real.log_two_lt_d9]
      have h₃ : M n + Real.log 2 ≤ 100 * w n := by
        have h₄ : M n ≤ 100 * (∑ p ∈ n.primeFactors, f p) * w n := by
          apply (all_log h₀).trans
          rw [mul_assoc, sum_mul, mul_sum]
          apply sum_le_sum
          intro p hp
          have hp' := Nat.prime_of_mem_primeFactors hp
          exact (ih _ (Nat.div_lt_self h₀ hp'.one_lt)).trans
            (mul_le_mul_of_nonneg_left (div_w hp'.pos n) (by norm_num))
        have h₅ := mul_le_mul_of_nonneg_right
          (prime_mass n.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp))
          (show 0 ≤ w n by linarith)
        linarith [Real.log_two_lt_d9]
      have hp := pos (n-1) (by omega)
      have hm := mpos (n:=n)
      have hs : a n ≤ a (n-1) + n.properDivisors.lcm a := by
        rw [recurrence n hn, add_mul, one_mul]
        exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
      unfold L
      rcases le_total (a (n-1)) (n.properDivisors.lcm a) with h|h
      · apply le_trans (Real.log_le_log (by exact_mod_cast pos n h₀)
          (show (a n:ℝ) ≤ ((n.properDivisors.lcm a : ℕ): ℝ)*2 by exact_mod_cast (show
            a n ≤ n.properDivisors.lcm a * 2 by omega)))
        rw [Real.log_mul (by positivity) (by positivity)]
        exact h₃
      · apply le_trans (Real.log_le_log (by exact_mod_cast pos n h₀)
          (show (a n:ℝ) ≤ (a (n-1):ℝ)*2 by exact_mod_cast (show
            a n ≤ a (n-1)*2 by omega)))
        rw [Real.log_mul (by positivity) (by positivity)]
        exact h₂
    · interval_cases n
      · norm_num [L, w, show a 0 = 0 by decide, Real.zero_rpow]
      · norm_num [L, w, show a 1 = 1 by decide]
      · have h₁ : 1 ≤ w 2 := Real.one_le_rpow (by norm_num) (by norm_num)
        rw [L, show a 2 = 3 by decide]
        norm_num
        linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (3:ℝ))]

end A211384BoxUpper
