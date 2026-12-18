import A211384Track21GcdMulti

/-!
# Repeated losses and recoveries below a first aligned decrease

At every odd multiple m t below the top, the l-row is at least B V.
At every x with an odd multiple in [l t,(l+1)t), it is at most V.
An x on either side of m t thus forces a jump on the corresponding row.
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
variable {m : ℕ}

theorem aligned_oscillation (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hm : ¬2∣m) (hl : m≤l) (hx : 1<x) (hy : ¬2∣y)
    (hi : l*(q-p)≤y*x) (hj : y*x<(l+1)*(q-p)) :
    mult l x≤V ∧ V*B≤ mult l (m*(q-p)) ∧
      (x< m*(q-p) → B*a (l*x)<a (l*(m*(q-p)))) ∧
      (m*(q-p)<x → B*a (m*(q-p))<a x) := by
  have hp := h.size
  have ht := h.grid_gap.1
  have hm₀ : 0< m := by omega
  have hy₀ : 0<y := by omega
  have h₀ : mult l x ≤ V := by
    have hu : l*y*x<l*(l+1)*(q-p) := by
      rw [mul_assoc,mul_assoc l];exact Nat.mul_lt_mul_of_pos_left hj hp
    have ha := mono_product he hp hx hy₀ (.inr hy) hu
    rw [←h.cofactor.1] at hi
    rw [←h.cofactor.2.1] at hj
    exact ha.trans ((h.monotone le_rfl hi hj.le (by omega)).trans_eq h.quotients.2.2.2.1)
  have h₁ : V*B≤ mult l (m*(q-p)) := by
    rw [←f.left]
    exact mono_product he hp ht hm₀ (.inr hm)
      (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (by omega) hp) (by omega))
  have h₂ := (Nat.mul_le_mul_right B h₀).trans h₁
  refine ⟨h₀,h₁,?_,?_⟩
  · intro h₄
    rw [mult_eq l x,mult_eq l (m*(q-p)),←mul_assoc,mul_comm B]
    exact (Nat.mul_le_mul_right _ h₂).trans_lt (Nat.mul_lt_mul_of_pos_left (increasing h₄)
      (hp.trans (mult_lower (Nat.mul_pos hm₀ (by omega)) _)))
  intro h₄
  have h₅ := increasing (Nat.mul_lt_mul_of_pos_left h₄ hp)
  rw [mult_eq l (m*(q-p)),mult_eq l x] at h₅
  have h₆ := (Nat.mul_le_mul_right _ h₂).trans_lt h₅
  rw [mul_assoc] at h₆
  exact Nat.lt_of_mul_lt_mul_left h₆

end A211384Track20
#print axioms A211384Track20.aligned_oscillation
