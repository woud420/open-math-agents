import A211384Track22FiniteShareDeleted
import A211384Track22FiniteSharePeak

/-!
# Local tests for every odd prime divisor of the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ShareAll (x v : Nat) :=
  ∀ r d, IsPrime r → r≠2 → x=r*d →
    let u := residual v (Q 2 d)
    u∣H 2 r d ∧ ShareDeleted x d u

theorem share_all_uniform (k m : Nat) :
    ∃ w, ∀ q x y j, Peak 2 q x → w≤x →
      (test 2 q x).oneSided (a (x-1)+2) → (test 2 q x).fits (a (x-1)+2) →
      a (x-1)<k*(slots 2 q x+1) → 0<y → y^8≤2*x → 0<j →
      multiplier (2*q*x)*j≤(2*x)^m*a y →
      ShareAll x (residual (lossDiv 2 q x) j) := by
  obtain ⟨w,hw⟩ := tie_earlier_gap k m
  refine ⟨w+26,?_⟩
  intro q x y j h hx hs hf hu hy he hj hm
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left x (by omega : 0<2*q)
  have hc : ¬IsPrime x := by
    intro hp
    have := h.step_strict (by omega) (by omega) hs hf
    rw [prime_step hp (by omega)] at this
    have := positive (by omega : 0<x-1)
    omega
  have hd := Nat.pos_of_dvd_of_pos (tie_share_dvd 2 q x).1
    (q_pos (by decide : 0<2) (by omega : 0<x))
  rw [share_loss_div (by decide : 1<2) hq (by omega),←residual_cancel hd]
  have hp := mul_pos_of_step (Nat.mul_pos (by omega : 0<2*q) (by omega : 0<x))
  have ht := hw _ (2*x) y h.before (by omega) hy he
  rw [Nat.mul_assoc k] at ht
  intro r d hr hr' hv
  exact share_quotient_gap h.before (by omega) hn hc hu
    (h.step_resets (by omega) (by omega) hs hf).2.1 hq (Nat.mul_pos hp hj)
    (ht.weaken (Nat.mul_le_mul_left k hm)) hr hr' hv

theorem share_all_descent (k m : Nat) :
    ∃ w, ∀ q x y j, Peak 2 q x → w≤x → ¬Nat.Prime x →
      (test 2 q x).oneSided (a (x-1)+2) →
      a (x-1)<k*(slots 2 q x+1) → 0<y → y^8≤2*x → 0<j →
      multiplier (2*q*x)*j≤(2*x)^m*a y →
      ¬ShareAll x (residual (lossDiv 2 q x) j) →
      FailedComposite 2 q x ∧ Earlier (2*q*x) := by
  obtain ⟨w,hw⟩ := share_all_uniform k m
  refine ⟨w+26,?_⟩
  intro q x y j h hx hc hs hu hy he hj hm hn
  exact h.test_descent (by omega) hc fun hf=>hn (hw q x y j h (by omega) hs hf hu hy he hj hm)

end A211384Rounding
#print axioms A211384Rounding.share_all_uniform
#print axioms A211384Rounding.share_all_descent
