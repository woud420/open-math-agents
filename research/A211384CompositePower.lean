import A211384CompositeProduct
import A211384BoxStrict
import Mathlib.Algebra.BigOperators.ModEq

/-!
# Simultaneous quotient gaps on prime-power chains

Suppose a unit occurs at p^(k+1), where p is an odd prime and k≥1.
Set X=a(p) and Y=X−1. The successive quotients from a(p) to a(p^(k+1))
have the form Y+z with z positive. The product of all z is congruent
to one modulo Y. Unless all quotients equal X, this product is at least
X. A weighted AM-GM inequality gives a(p^(k+1))≥X(Y+t)^k for every
positive t with t^k≤X. The strict-growth theorem at p² removes the
equality case for all sufficiently large p, uniformly in k.
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter Finset

set_option maxHeartbeats 1800000

variable {p k t Y : ℕ}

private theorem weighted_step {y x t : ℝ} (hy : 0≤y) (hx : 0≤x) (ht : 0<t) :
    (x/t)^(t/(y+t)) ≤ (y+x)/(y+t) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hy (by positivity : 0≤y+t))
    (div_nonneg ht.le (by positivity : 0≤y+t)) (by norm_num : (0:ℝ)≤1)
    (div_nonneg hx ht.le) (by rw [← add_div,div_self (by positivity)])
  rw [Real.one_rpow,one_mul] at h
  convert h using 1
  field_simp

theorem shifted_product (f : ℕ → ℕ) (ht : 0<t) (hf : t^k ≤ ∏ i∈range k, f i) :
    (Y+t)^k ≤ ∏ i∈range k, (Y+f i) := by
  have hy : 0 < (Y:ℝ)+t := by positivity
  have ht' : (0:ℝ)<t := by exact_mod_cast ht
  have h : (1:ℝ) ≤ (∏ i∈range k, ((f i:ℝ)/t)) ^ ((t:ℝ)/((Y:ℝ)+t)) := by
    apply Real.one_le_rpow _ (by positivity)
    rw [prod_div_distrib,prod_const,card_range]
    exact (one_le_div (by positivity)).mpr (by exact_mod_cast hf)
  rw [← Real.finsetProd_rpow _ (fun i => ((f i:ℝ)/t)) (by intros;positivity)] at h
  have hr := h.trans (prod_le_prod₀ (s:=range k) (by intros;positivity) (fun i _ =>
    weighted_step (Nat.cast_nonneg Y) (Nat.cast_nonneg (f i)) ht'))
  rw [prod_div_distrib,prod_const,card_range] at hr
  exact_mod_cast (one_le_div (by positivity)).mp hr

private def step (p i : ℕ) := a (p^(i+2)) / a (p^(i+1))

private theorem telescoping (p k : ℕ) :
    a p * (∏ i∈range k, step p i) = a (p^(k+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ,←mul_assoc,ih,step]
    exact Nat.mul_div_cancel' (term_dvd (pow_dvd_pow p (by omega : k+1≤k+2)))

private theorem quotient (hp : p.Prime) (hp₃ : 3≤p)
    (hu : a (p^(k+1)) = a (p^(k+1)-1)+1) (i : ℕ) (hi : i∈range k) :
    a p ≤ step p i := by
  have hs : p-1∣p^(k+1)-1 := by
    simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd (k+1))
  have hi' := mem_range.mp hi
  apply (Nat.le_div_iff_mul_le (pos _ (pow_pos hp.pos (i+1)))).mpr
  have h := product_lower hu (pow_pos hp.pos (i+1)) (pow_dvd_pow _ (by omega)) hp hp₃ hs
  rwa [show i+2=(i+1)+1 by rfl,pow_succ p (i+1)]

private theorem mod_prod (f : ℕ → ℕ) (hs : ∀ i∈range k, 0<f i)
    (h₁ : 1 ≡ (Y+1) * (∏ i∈range k, (Y+f i)) [MOD Y]) :
    (∀ i∈range k, f i = 1) ∨ Y+1 ≤ ∏ i∈range k, f i := by
  have h₂ (i : ℕ) : Y+i ≡ i [MOD Y] := by simp [Nat.ModEq]
  have h₃ : 1 ≡ ∏ i∈range k, f i [MOD Y] :=
    h₁.trans (by simpa using (h₂ 1).mul (Nat.ModEq.prod
      (s:=range k) (f:=fun i => Y+f i) (g:=f) (fun i _ => h₂ (f i))))
  have h₄ : 1 ≤ ∏ i∈range k, f i := prod_pos hs
  by_cases h : (∏ i∈range k, f i)=1
  · exact Or.inl ((prod_eq_one_iff_of_one_le (by exact hs)).mp h)
  have h₅ := Nat.le_of_dvd (show 0<(∏ i∈range k, f i)-1 by omega)
    ((Nat.modEq_iff_dvd' h₄).mp h₃)
  exact Or.inr (by omega)

theorem prime_power_gaps (hp : p.Prime) (hp₃ : 3≤p)
    (hu : a (p^(k+1)) = a (p^(k+1)-1)+1) :
    (∀ i≤k, a (p^(i+1)) = (a p)^(i+1)) ∨
      ∃ f : ℕ → ℕ, (∀ i∈range k, 0<f i) ∧ a p ≤ ∏ i∈range k, f i ∧
        (∀ i∈range k, a (p^(i+2)) = a (p^(i+1)) * (a (p-1)+f i)) ∧
        ∀ t : ℕ, 0<t → t^k ≤ a p → a p*(a (p-1)+t)^k ≤ a (p^(k+1)) := by
  let f (i : ℕ) := step p i - a (p-1)
  have hx := OMA.A211384.prime_increment p hp₃ hp
  have h₀ (i : ℕ) (hi : i∈range k) : 0<f i ∧ a (p-1)+f i=step p i := by
    have := quotient hp hp₃ hu i hi
    unfold f
    omega
  have h₁ (i : ℕ) (hi : i≤k) :
      a p*(∏ j∈range i, (a (p-1)+f j)) = a (p^(i+1)) := by
    rw [←telescoping p i]
    exact congrArg (a p*·) (prod_congr rfl (fun j hj =>
      (h₀ j (mem_range.mpr ((mem_range.mp hj).trans_le hi))).2))
  have h₂ : 1 ≡ (a (p-1)+1) * (∏ i∈range k, (a (p-1)+f i)) [MOD a (p-1)] := by
    rw [←hx,h₁ k le_rfl,hu]
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    rw [Nat.add_sub_cancel]
    exact term_dvd (by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd (k+1)))
  rcases mod_prod f (fun i hi => (h₀ i hi).1) h₂ with h|h
  · left
    intro i hi
    rw [← h₁ i hi]
    have h₃ : (∏ j∈range i, (a (p-1)+f j)) = ∏ _j∈range i, a p :=
      prod_congr rfl fun j hj => by
        rw [h j (mem_range.mpr ((mem_range.mp hj).trans_le hi)),←hx]
    rw [h₃,prod_const,card_range,pow_succ']
  rw [←hx] at h
  refine Or.inr ⟨f,(fun i hi => (h₀ i hi).1),h,?_,?_⟩
  · intro i hi
    rw [(h₀ i hi).2,step]
    exact (Nat.mul_div_cancel' (term_dvd (pow_dvd_pow p (by omega : i+1 ≤ i+2)))).symm
  intro t ht ht'
  rw [← h₁ k le_rfl]
  exact Nat.mul_le_mul_left _ (shifted_product f ht (ht'.trans h))

theorem eventual_power :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ k : ℕ, 0<k →
      a (p^(k+1)) = a (p^(k+1)-1)+1 →
      ∀ t : ℕ, 0<t → t^k ≤ a p → a p*(a (p-1)+t)^k ≤ a (p^(k+1)) := by
  filter_upwards [A211384Vaughan.prime_square_strict,eventually_ge_atTop 3]
    with p hs hp₃ hp k hk hu
  obtain ⟨_,_,_,_,h⟩ := (prime_power_gaps hp hp₃ hu).resolve_left
    (fun h => (hs hp).ne' (h 1 hk))
  exact h

end A211384Composite

#print axioms A211384Composite.eventual_power
