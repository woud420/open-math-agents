import A211384SuperTripleInteriorAverage

/-!
# Comparing rewards with the total growth on the doubled interval
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Interior

variable {n m u v w i j k K b c : ℕ}

open Finset Uniform.Grid
variable {s : Finset ℕ}

theorem sum_progress (hs : ∀ p ∈ s, 0<p) (hb : 0<b) (hl : b≤v) (hc : 2*k<c)
    (h : ∀ d, b<d → d≤v → s.card≤K*(exceptions2 s d).card ∨
      c*(a d-a (d-1)) ≤ k*a d) :
    (s.card:ℝ) * (f v - f b) ≤
      2*K*(mean s v - mean s b) + v*(s.card*(2*(k:ℝ)/c)) := by
  induction v,hl using Nat.le_induction with
  | base =>
    rw [sub_self,sub_self,mul_zero,mul_zero,zero_add]
    positivity
  | succ v hv ih =>
    have h₁ := ih (fun d hd he => h d hd (by omega))
    have h₂ := progress hs (by omega : 1<v+1) hc (h _ (by omega) le_rfl)
    rw [Nat.add_sub_cancel] at h₂
    push_cast
    linarith only [h₁,h₂]

theorem average (hv : Q 2 n=2) (hb : 0<b) (hl : b≤c) (hc : 2*k<c)
    (hn : 0<n) (hs : 0<s.card)
    (ht : ∀ p ∈ s, n<p*b ∧ p*c<2*n)
    (hg : 2*(K:ℝ)*L 2 + 2*k < f c - f b) :
    ∃ d, b<d ∧ d≤c ∧ K*(exceptions2 s d).card<s.card ∧
      k*a d<c*(a d-a (d-1)) := by
  by_contra! he
  have hs₀ : ∀ p ∈ s, 0<p := fun p hp => Nat.pos_of_mul_pos_right (hn.trans (ht p hp).1)
  have h := sum_progress (K:=K) hs₀ hb hl hc (fun d hd he' =>
    or_iff_not_imp_left.mpr (fun hh => he d hd he' (lt_of_not_ge hh)))
  have h₀ : mean s c - mean s b ≤ s.card * L 2 := by
    unfold mean
    rw [←sum_sub_distrib,←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro p hp
    have h₁ := f_mono (Nat.mul_pos (hs₀ p hp) (by omega : 0<c)) (ht p hp).2.le
    have h₂ := f_mono hn (ht p hp).1.le
    have h₃ : f (2*n) = L 2 + f n := by
      unfold f
      rw [←mul_Q,hv,Uniform.Grid.L_mul (by decide : 0<2) (apos hn)]
    linarith
  have h₁ : (0:ℝ)<c := by exact_mod_cast (by omega : 0<c)
  have h₂ : (c:ℝ)*(s.card*(2*(k:ℝ)/c)) = s.card*(2*(k:ℝ)) := by
    field_simp
  rw [h₂] at h
  have h₃ : (0:ℝ)<s.card := by exact_mod_cast hs
  linarith only [h, mul_le_mul_of_nonneg_left h₀ (by positivity : 0≤2*(K:ℝ)),
    mul_lt_mul_of_pos_left hg h₃]

end Interior

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Interior.sum_progress
#print axioms SuperGrowth.Triple.Interior.average
