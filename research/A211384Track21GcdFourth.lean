import A211384Track21GcdFar
import A211384Track21QuadFloor
import A211384Track21GridTwice

/-!
# Strict decline at every small proper reduction of the gap

For l ≥ 4 a constant row would keep the quadrupling quotient
unchanged from d to a multiple beyond p−1.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

theorem aligned_flat_four (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d) (hl : 2<l)
    (h₀ : mult r (l*d)≤ mult r ((l+1)*d)) :
    1250000<d ∧ mult 4 ((r*l+1)*d)=mult 4 d := by
  obtain ⟨k,hk,hk'⟩ := aligned_pure h f he hb
  have hl₀ : 4∣l := by
    have hk₂ : 2≤k := by by_contra! hh;rw [show k=1 by omega] at hk';omega
    rw [hk'];exact pow_dvd_pow 2 hk₂
  have hy : ¬2∣r*l+1 := by have := dvd_mul_of_dvd_right hl₀ r;omega
  have hy' : r*l+1<r*(l+1) := by rw [Nat.mul_succ];omega
  have h₁ := (aligned_plateau h f he hb hd hr ht h₀ (by omega) hy' hy hl₀).1
  refine ⟨?_,h₁⟩
  by_contra! hh
  have h₂ := (aligned_flat_lower h f he hb hd hr ht h₀).1
  have h₃ : 4*((r*l+1)*d)<l*(l+1)*(q-p) := by
    have hi := Nat.mul_lt_mul_of_pos_right hy' (by omega : 0<d)
    rw [mul_comm r (l+1),mul_assoc,←ht] at hi
    rw [mul_assoc l]
    exact (Nat.mul_lt_mul_of_pos_left hi (by decide : 0<4)).trans_le
      (Nat.mul_le_mul_right _ (by omega))
  have hp := (aligned_bounds h).2.2
  have h₄ := h.cofactor.1
  rw [ht,mul_left_comm,←mul_assoc] at h₄
  have h₅ := far_q4 he h₃ (by rw [Nat.succ_mul];omega)
  rw [h₁] at h₅
  exact h₅.not_ge (early_q4 h₂ hh)

theorem aligned_flat_range (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d)
    (h₀ : mult r (l*d)≤ mult r ((l+1)*d)) :
    1250000<d ∨ (l=2 ∧ 105105≤d) := by
  rcases h.limits.2.1.eq_or_lt with hh|hh
  · exact .inr ⟨hh.symm,(aligned_flat_lower h f he hb hd hr ht h₀).1⟩
  exact .inl (aligned_flat_four h f he hb hd hr ht hh h₀).1

theorem aligned_all_strict (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d)
    (hu : d≤1250000) (ho : l≠2 ∨ (r≠3 ∧ r≠5)) :
    mult r ((l+1)*d)< mult r (l*d) := by
  by_contra! hh
  obtain ⟨hl,hd₀⟩ := (aligned_flat_range h f he hb hd hr ht hh).resolve_left hu.not_gt
  have hp := (aligned_square_far h f he (by omega)).2
  rw [hl,ht] at hp
  have hr' : 3≤r := by by_contra! hx;have := Nat.mul_le_mul (show r≤2 by omega) hu;omega
  have h₁ := (aligned_flat_lower h f he hb hd hr ht hh).2
  rw [hl] at h₁
  by_cases h₀ : r%3=1
  · have := (h₁ (2*r+1) 3 (by omega) (by omega) (by omega) (by omega) le_rfl).1
    omega
  by_cases h₀' : 6≤r
  · by_cases h₃ : r%3=0
    · have := (h₁ (2*r+3) 3 (by omega) (by omega) (by omega) (by omega) le_rfl).1
      omega
    have := (h₁ (2*r+5) 3 (by omega) (by omega) (by omega) (by omega) le_rfl).1
    omega
  omega

end A211384Track20
#print axioms A211384Track20.aligned_flat_four
#print axioms A211384Track20.aligned_flat_range
#print axioms A211384Track20.aligned_all_strict
