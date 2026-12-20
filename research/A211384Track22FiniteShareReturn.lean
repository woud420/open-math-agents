import A211384Track22FiniteShareInterval
import A211384Track22FiniteRatioObstruction

/-!
# A second large modulus carrying three independent earlier primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ShareReturn (n x c m b : Nat) :=
  ∃ t d, x=15*t ∧ 5*t<d ∧ d≤6*t ∧
    a (3*t)*a (5*t)<c*d^(m+1)*modulus d ∧
    TieMarkedTriple d b ∧ OddObstruction n d (c*d^(m+1))

theorem share_return (k m b : Nat) (hb : 3≤b) :
    ∃ w, ∀ q x j, Peak 2 q x → w≤x →
      (test 2 q x).oneSided (a (x-1)+2) → (test 2 q x).fits (a (x-1)+2) →
      a (x-1)<k*(slots 2 q x+1) → 0<j → multiplier (2*q*x)*j≤x^m →
      ¬ThreeDistinct (residual (lossDiv 2 q x) j) →
      ShareReturn (2*q*x) x (k*3^m) m b := by
  obtain ⟨w,hw⟩ := share_pair_interval k m
  obtain ⟨v,hv⟩ := tie_marked_uniform b (k*3^m) (m+1) hb
  obtain ⟨u,hu⟩ := ratio_obstruction_uniform (k*3^m) (m+1)
  refine ⟨w+3*(v+u)+26,?_⟩
  intro q x j h hx hs hf hh hj hm he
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
  rw [share_loss_div (by decide : 1<2) hq (by omega),←residual_cancel hd] at he
  have hp := mul_pos_of_step (Nat.mul_pos (by omega : 0<2*q) (by omega : 0<x))
  obtain ⟨t,d,ht,hi,hj',hk⟩ := hw _ q x _ h.before (by omega) hn hq hc
    (h.step_resets (by omega) (by omega) hs hf).2.1 hh (Nat.mul_pos hp hj) hm he
  exact ⟨t,d,ht,hi,hj',hk,
    hv _ d (3*t) (5*t) h.before (by omega) (by omega) (by omega) (by omega) hk,
    hu _ d (3*t) (5*t) h.before (by omega) (by omega) (by omega) (by omega) hk⟩

theorem share_return_descent (k m b : Nat) (hb : 3≤b) :
    ∃ w, ∀ q x j, Peak 2 q x → w≤x → ¬Nat.Prime x →
      (test 2 q x).oneSided (a (x-1)+2) →
      a (x-1)<k*(slots 2 q x+1) → 0<j → multiplier (2*q*x)*j≤x^m →
      ¬ThreeDistinct (residual (lossDiv 2 q x) j) →
      ¬ShareReturn (2*q*x) x (k*3^m) m b →
      FailedComposite 2 q x ∧ Earlier (2*q*x) := by
  obtain ⟨w,hw⟩ := share_return k m b hb
  refine ⟨w+26,?_⟩
  intro q x j h hx hc hs hh hj hm he ht
  exact h.test_descent (by omega) hc fun hf=>ht (hw q x j h (by omega) hs hf hh hj hm he)

end A211384Rounding
#print axioms A211384Rounding.share_return
#print axioms A211384Rounding.share_return_descent
