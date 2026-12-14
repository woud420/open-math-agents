import A211384GreedyQuarticSharp
import Mathlib.Analysis.MeanInequalities

/-!
# Shifted products for arbitrary chains

The weighted AM-GM argument from A211384CompositePower is included here
to avoid importing the asymptotic strict-square theorem.
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

open Finset

variable {k t Y : ℕ}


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
  have hr := h.trans (Finset.prod_le_prod (s:=range k) (by intros;positivity) (fun i _ =>
    weighted_step (Nat.cast_nonneg Y) (Nat.cast_nonneg (f i)) ht'))
  rw [prod_div_distrib,prod_const,card_range] at hr
  exact_mod_cast (one_le_div (by positivity)).mp hr


theorem offset_prod (d m k : ℕ) :
    offsets d m k=∏ i∈range k, extra d (d^i*m) := by
  induction k with
  | zero => simp [offsets]
  | succ k ih => rw [offsets,ih,prod_range_succ]

theorem term_prod {d m k n : ℕ} (hd : 2≤d) (hm : 0<m) (hn : Bad n)
    (hb : d-1∣n-1) (h : d^k*m∣n) :
    a (d^k*m)=a m*∏ i∈range k, (a (d-1)+extra d (d^i*m)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h ⊢
    have ht := (dvd_mul_left (d^k*m) d).trans h
    rw [(lifted hd (Nat.mul_pos (pow_pos (by omega) k) hm) hn hb ht).2,
      ih ht,prod_range_succ,mul_assoc]

theorem mean_bound {d m k n t : ℕ} (hd : 2≤d) (hm : 0<m) (hn : Bad n)
    (hb : d-1∣n-1) (h : d^k*m∣n) (ht : 0<t) (hs : t^k≤offsets d m k) :
    a m*(a (d-1)+t)^k≤a (d^k*m) := by
  rw [term_prod hd hm hn hb h]
  rw [offset_prod] at hs
  exact Nat.mul_le_mul_left _ (shifted_product _ ht hs)

#print axioms mean_bound
end A211384Greedy
