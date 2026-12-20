import A211384Track22FiniteShareCount

/-!
# An earlier unit from a denominator with too few primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem share_loss_uniform (m k : Nat) :
    ∃ w, ∀ q x y j, Peak 2 q x → w≤x →
      (test 2 q x).oneSided (a (x-1)+2) → (test 2 q x).fits (a (x-1)+2) →
      a (x-1)<k*(slots 2 q x+1) → 0<y → y^8≤2*x → 0<j →
      multiplier (2*q*x)*j≤(2*x)^m*a y →
      ShareCount x (residual (lossDiv 2 q x) j) := by
  obtain ⟨w,hw⟩ := share_trace_peak 3 m k (by decide)
  refine ⟨w,?_⟩
  intro q x y j h hx hs hf hu hy he hj hm
  have hq := h.pair.right.large
  have hx' := h.base
  have hp := mul_pos_of_step (Nat.mul_pos (by omega : 0<2*q) (by omega : 0<x))
  have hh := (hw q x _ y h hx hs hf hu hy he (Nat.mul_pos hp hj) hm).count (by omega)
  have hd := Nat.pos_of_dvd_of_pos (tie_share_dvd 2 q x).1
    (q_pos (by decide : 0<2) (by omega : 0<x))
  rwa [share_loss_div (by decide : 1<2) hq (by omega),←residual_cancel hd]

theorem share_loss_descent (m k : Nat) :
    ∃ w, ∀ q x y j, Peak 2 q x → w≤x → ¬Nat.Prime x →
      (test 2 q x).oneSided (a (x-1)+2) →
      a (x-1)<k*(slots 2 q x+1) → 0<y → y^8≤2*x → 0<j →
      multiplier (2*q*x)*j≤(2*x)^m*a y →
      ¬ShareCount x (residual (lossDiv 2 q x) j) →
      FailedComposite 2 q x ∧ Earlier (2*q*x) := by
  obtain ⟨w,hw⟩ := share_loss_uniform m k
  refine ⟨w+26,?_⟩
  intro q x y j h hx hc hs hu hy he hj hm hn
  exact h.test_descent (by omega) hc fun hf=>hn (hw q x y j h (by omega) hs hf hu hy he hj hm)

theorem share_denominator (m k : Nat) :
    ∃ w, ∀ q x, Peak 2 q x → w≤x →
      (test 2 q x).oneSided (a (x-1)+2) → (test 2 q x).fits (a (x-1)+2) →
      a (x-1)<k*(slots 2 q x+1) → multiplier (2*q*x)≤x^m →
      ShareCount x (lossDiv 2 q x) := by
  obtain ⟨w,hw⟩ := share_loss_uniform m k
  refine ⟨w,?_⟩
  intro q x h hx hs hf hu hm
  have hv := h.base
  have ht := hw q x 1 1 h hx hs hf hu (by decide) (by rw [Nat.one_pow];omega) (by decide)
    (by rw [Nat.mul_one,show a 1=1 by decide,Nat.mul_one]
        exact Nat.le_trans hm (Nat.pow_le_pow_left (by omega) _))
  simpa [residual] using ht

end A211384Rounding
#print axioms A211384Rounding.share_loss_uniform
#print axioms A211384Rounding.share_loss_descent
#print axioms A211384Rounding.share_denominator
