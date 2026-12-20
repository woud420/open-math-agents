import A211384Track22FiniteShareLocked

/-!
# A failed rounding proposal unless two prescribed multipliers have large prime powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem share_locked_uniform (k m : Nat) :
    ∃ w, ∀ q x y j, Peak 2 q x → w≤x →
      (test 2 q x).oneSided (a (x-1)+2) → (test 2 q x).fits (a (x-1)+2) →
      a (x-1)<k*(slots 2 q x+1) → 0<y → y^8≤2*x → 0<j →
      multiplier (2*q*x)*j≤(2*x)^m*a y →
      ¬ThreeDistinct (residual (lossDiv 2 q x) j) →
      ShareLocked x (residual (lossDiv 2 q x) j) (k*(multiplier (2*q*x)*j)) := by
  obtain ⟨w,hw⟩ := tie_earlier_gap k m
  obtain ⟨v,hv⟩ := share_loss_uniform m k
  refine ⟨w+v+26,?_⟩
  intro q x y j h hx hs hf hu hy he hj hm ht
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left x (by omega : 0<2*q)
  have hc : ¬IsPrime x := by
    intro hp
    have := h.step_strict (by omega) (by omega) hs hf
    rw [prime_step hp (by omega)] at this
    have := positive (by omega : 0<x-1)
    omega
  have hh := (hv q x y j h (by omega) hs hf hu hy he hj hm).resolve_left ht
  have hp := q_pos (by decide : 0<2) (by omega : 0<x)
  have hd := Nat.pos_of_dvd_of_pos (tie_share_dvd 2 q x).1 hp
  have h₁ := hw _ (2*x) y h.before (by omega) hy he
  rw [Nat.mul_assoc k] at h₁
  have h₂ := h₁.weaken (Nat.mul_le_mul_left k hm)
  have hr := Nat.mul_pos
    (mul_pos_of_step (Nat.mul_pos (by omega : 0<2*q) (by omega : 0<x))) hj
  have hl : tieShare 2 q x ≤ multiplier (2*q*x)*j *
      residual (tieShare 2 q x) (multiplier (2*q*x)*j) := by
    rw [Nat.mul_comm (multiplier (2*q*x)*j)]
    exact Nat.le_trans (Nat.le_of_eq (residual_mul (tieShare 2 q x) (multiplier (2*q*x)*j)).symm)
      (Nat.mul_le_mul_left _ (Nat.gcd_le_right _ hr))
  have ha := Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left k
    (Nat.le_trans (tie_share_slots (by decide : 1<2) hq (by omega)) hl))
  rw [←Nat.mul_assoc k,tie_share_pitch (by decide : 1<2) hq (by omega),←residual_cancel hp] at ha
  rw [share_loss_div (by decide : 1<2) hq (by omega),←residual_cancel hd,
    tie_share_pitch (by decide : 1<2) hq (by omega),←residual_cancel hp] at ht hh ⊢
  exact share_locked h.before (by omega) hn hc
    (h.step_resets (by omega) (by omega) hs hf).2.1 h₂ ha ht hh.2

theorem share_locked_descent (k m : Nat) :
    ∃ w, ∀ q x y j, Peak 2 q x → w≤x → ¬Nat.Prime x →
      (test 2 q x).oneSided (a (x-1)+2) →
      a (x-1)<k*(slots 2 q x+1) → 0<y → y^8≤2*x → 0<j →
      multiplier (2*q*x)*j≤(2*x)^m*a y →
      ¬ThreeDistinct (residual (lossDiv 2 q x) j) →
      ¬ShareLocked x (residual (lossDiv 2 q x) j) (k*(multiplier (2*q*x)*j)) →
      FailedComposite 2 q x ∧ Earlier (2*q*x) := by
  obtain ⟨w,hw⟩ := share_locked_uniform k m
  refine ⟨w+26,?_⟩
  intro q x y j h hx hc hs hu hy he hj hm ht hn
  exact h.test_descent (by omega) hc fun hf=>hn (hw q x y j h (by omega) hs hf hu hy he hj hm ht)

end A211384Rounding
#print axioms A211384Rounding.share_locked_uniform
#print axioms A211384Rounding.share_locked_descent
