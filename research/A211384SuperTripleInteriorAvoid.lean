import A211384SuperTripleInteriorSum

/-!
# Avoiding any set with bounded total logarithmic growth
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

variable {P : ℕ → Prop} {g : ℕ → ℝ} {R : ℝ}

theorem sum_away (hpos : ∀ d, 1<d → 0≤g d)
    (hcap : ∀ d, 1<d → P d → f d - f (d-1) ≤ g d) (hs : ∀ p ∈ s, 0<p) (hb : 0<b) (hl : b≤v) (hc : 2*k<c)
    (h : ∀ d, b<d → d≤v → ¬P d → s.card≤K*(exceptions2 s d).card ∨
      c*(a d-a (d-1)) ≤ k*a d) :
    (s.card:ℝ) * (f v - f b) ≤
      2*K*(mean s v - mean s b) + v*(s.card*(2*(k:ℝ)/c)) + s.card * ∑ d ∈ Ioc b v, g d := by
  induction v,hl using Nat.le_induction with
  | base =>
    rw [sub_self,sub_self,mul_zero,mul_zero,zero_add]
    simp
    positivity
  | succ v hv ih =>
    have h₁ := ih (fun d hd he => h d hd (by omega))
    rw [Finset.sum_Ioc_succ_top hv]
    push_cast
    by_cases hp : P (v+1)
    · have h₂ := hcap (v+1) (by omega) hp
      rw [Nat.add_sub_cancel] at h₂
      have h₃ : mean s v ≤ mean s (v+1) := by
        apply sum_le_sum
        intro p hp'
        exact f_mono (Nat.mul_pos (hs p hp') (by omega)) (Nat.mul_le_mul_left _ (by omega))
      have h₄ : 0 ≤ (s.card:ℝ)*(2*(k:ℝ)/c) := by positivity
      linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) s.card),
        mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) K),h₄]
    have h₂ := progress hs (by omega : 1<v+1) hc (h _ (by omega) le_rfl hp)
    rw [Nat.add_sub_cancel] at h₂
    linarith only [h₁,h₂,mul_nonneg (Nat.cast_nonneg (α:=ℝ) s.card) (hpos (v+1) (by omega))]

theorem away (hpos : ∀ d, 1<d → 0≤g d)
    (hcap : ∀ d, 1<d → P d → f d - f (d-1) ≤ g d)
    (hg₀ : ∑ d ∈ Ioc b c, g d ≤ R) (hv : Q 2 n=2) (hb : 0<b) (hl : b≤c) (hc : 2*k<c)
    (hn : 0<n) (hs : 0<s.card)
    (ht : ∀ p ∈ s, n<p*b ∧ p*c<2*n)
    (hg : 2*(K:ℝ)*L 2 + 2*k + R < f c - f b) :
    ∃ d, b<d ∧ d≤c ∧ ¬P d ∧ K*(exceptions2 s d).card<s.card ∧
      k*a d<c*(a d-a (d-1)) := by
  by_contra! he
  have hs₀ : ∀ p ∈ s, 0<p := fun p hp => Nat.pos_of_mul_pos_right (hn.trans (ht p hp).1)
  have h := sum_away (K:=K) hpos hcap hs₀ hb hl hc (fun d hd he' hd' =>
    or_iff_not_imp_left.mpr (fun hh => he d hd he' hd' (lt_of_not_ge hh)))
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
    mul_lt_mul_of_pos_left hg h₃, mul_le_mul_of_nonneg_left hg₀ h₃.le]

end Interior

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Interior.sum_away
#print axioms SuperGrowth.Triple.Interior.away
