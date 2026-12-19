import A211384Track22GridFourth
import A211384Track22FiniteGridJump

/-!
# Uniform consequences of the shifted quotient bounds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.earlier_grid_fourth (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hg : OddRoom q z k) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hq : q≤23 ∨ Q 2 q*Q 2 (q/2)≤Q 2 z) (hj : a z≤4*(a (z-1)+2)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent hz hc fun hf=>Nat.not_le_of_lt (h.grid_fourth hz hg hs hf hq).2.1 hj

theorem grid_fourth_uniform (b : Nat) :
    ∃ w, ∀ q z k, Peak 2 q z → 26≤z → w≤z → q≤b → ¬Nat.Prime z → OddRoom q z k →
      (test 2 q z).oneSided (a (z-1)+2) → a z≤4*(a (z-1)+2) →
      FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  obtain ⟨w,hw⟩ := doubling_bound (a (2*b)*a b)
  refine ⟨w,?_⟩
  intro q z k h hz hl hq hc hg hs hj
  refine h.earlier_grid_fourth hz hc hg hs (.inr ?_) hj
  have hh := h.pair.right.large
  have ha := Nat.le_mul_of_pos_right (Q 2 q) (positive (by omega : 0<q))
  have hb := Nat.le_mul_of_pos_right (Q 2 (q/2)) (positive (by omega : 0<q/2))
  rw [quot] at ha hb
  refine Nat.le_trans (Nat.mul_le_mul
    (Nat.le_trans ha (term_mono (by omega : 2*q≤2*b)))
    (Nat.le_trans hb (term_mono (by omega : 2*(q/2)≤b)))) ?_
  apply Nat.le_of_not_lt
  intro he
  have hn := Nat.mul_le_mul_right z hh
  exact Nat.not_lt_of_ge hl (hw _ z h.before (by rw [Nat.mul_assoc];omega) (Nat.le_of_lt he))

theorem grid_extra_uniform (r s q x k : Nat) :
    ∃ w, ∀ t, Peak 2 q (r*(s*(t*x))) → IsPrime r → IsPrime s → IsPrime t →
      0<x → 100≤r → r<s → ThreePrimesOnly r s t x → 26≤r*(s*(t*x)) →
      (test 2 q (r*(s*(t*x)))).oneSided (a (r*(s*(t*x))-1)+2) →
      (test 2 q (r*(s*(t*x)))).fits (a (r*(s*(t*x))-1)+2) →
      w≤t → k*a (r*(s*(t*x))) ≤ Q 2 (q*(r*(s*(t*x))))*a (r*(s*(t*x))-1) := by
  obtain ⟨w,hw⟩ := interp_extra_unbounded doubling_bound r s q x k
  refine ⟨w,?_⟩
  intro t h hr hs ht hx hv hl hc hz ha hf hn
  obtain ⟨he,_,hm⟩ := h.step_resets (by omega) (by omega) ha hf
  exact hw t h hr hs ht hx hv hl hc he hm hn

end A211384Rounding
#print axioms A211384Rounding.Peak.earlier_grid_fourth
#print axioms A211384Rounding.grid_fourth_uniform
#print axioms A211384Rounding.grid_extra_uniform
