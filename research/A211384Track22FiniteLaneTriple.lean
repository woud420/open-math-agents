import A211384Track22FiniteLaneControl
import A211384Track22FiniteGridJump

/-!
# A first obstruction for every three-prime base outside the two jump patterns
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.lane_three_trace (h : Peak 2 q (r*(s*(t*x))))
    (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hi : r<s) (hj : s<t) (hx : 0<x) (hc : ThreePrimesOnly r s t x)
    (hz : 315≤r*(s*(t*x)))
    (ha : (test 2 q (r*(s*(t*x)))).oneSided (a (r*(s*(t*x))-1)+2))
    (hf : (test 2 q (r*(s*(t*x)))).fits (a (r*(s*(t*x))-1)+2))
    (he : ¬JumpAlternative 2 q (r*(s*(t*x)))) :
    ∃ d u v, r*(s*(t*x))≤8*d ∧ 2*d<r*(s*(t*x)) ∧ d≤2*u ∧ 5*d≤6*v ∧
      v<2*q*(r*(s*(t*x))) ∧ a u*a v<1*d*modulus d := by
  have hg : (r=2 ∧ s=3 ∧ t=5) ∨ (r=3 ∧ s=5 ∧ t=7) := by
    by_contra hh
    exact he (h.grid_three_alternative hr hs ht hi hj hx hc (by omega)
      (.inr (by omega)) ha hf).1
  have hq := h.pair.right.large
  have hn := lt_index (by omega : 1<2*q) (by omega : 0<r*(s*(t*x)))
  have hm := (h.step_resets (by omega) (by omega) ha hf).2.1
  have hh := h.step_strict (by omega) (by omega) ha hf
  have hp : G 2 q (r*(s*(t*x)))≤Q 2 (r*(s*(t*x))) := Nat.le_of_dvd
    (q_pos (by decide) (by omega)) (Nat.gcd_dvd_left ..)
  have hu : a (r*(s*(t*x))-1)<2*Q 2 (r*(s*(t*x))) :=
    Nat.lt_of_not_ge fun hl=>he (h.binary_alternative (by omega) ha hf (by omega))
  rcases hg with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [show 2*(3*(5*x))=30*x by omega] at hm hu
    obtain ⟨d,hd,hv,h₁,_⟩ := h.before.small_thirty_four (by omega) (by omega) hc hm hu
    exact ⟨d,6*x,10*x,by omega,by omega,by omega,by omega,by omega,by rwa [Nat.one_mul]⟩
  rw [show 3*(5*(7*x))=105*x by omega] at hm hu hh
  obtain ⟨d,hd,hv,h₁,_⟩ := h.before.small_105_four (by omega) (by omega) hc hh hm hu
  exact ⟨d,10*x,14*x,by omega,by omega,by omega,by omega,by omega,by rwa [Nat.one_mul]⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.lane_three_trace
