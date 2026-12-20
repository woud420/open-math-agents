import A211384Track22FiniteTieLanePair

/-!
# Tighter list of supports and a strictly smaller doubling violation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieLane (r s t : Nat) :=
  (r=3 ∧ (s=5 ∨ (s=7 ∧ (t=11 ∨ t=13)) ∨ (s=11 ∧ (t=13 ∨ t=17 ∨ t=19)) ∨
    (s=13 ∧ t=17))) ∨ (r=7 ∧ s=11 ∧ t=13)

theorem Prior.tie_lane (h : Prior n) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hl : 3≤r) (hi : r<s) (hj : s<t) (hx : 0<x)
    (hc : OddSupport r s t x) (hn : r*(s*(t*x))<n)
    (hm : a (2*(r*(s*(t*x))))=modulus (2*(r*(s*(t*x)))))
    (hu : a (r*(s*(t*x))-1)<2*Q 2 (r*(s*(t*x)))) :
    TieLane r s t := by
  by_cases he : LaneException r s t
  case neg =>
    have ha := h.lane_bound hr hs ht hl hi hj hx hc hn hm he
    have hb := Nat.mul_le_mul hl (Nat.mul_le_mul (by omega : 2≤s) hx)
    have hv := Nat.mul_le_mul_left (Q 2 (r*(s*(t*x))))
      (Nat.le_trans (by decide : 2≤a 2) (term_mono (by omega : 2≤r*(s*x))))
    rw [Nat.mul_comm _ 2] at hv
    omega
  by_cases hh : 13≤s ∧ 19≤t ∧ r=3
  · obtain ⟨h₁,h₂,rfl⟩ := hh
    have hv := Nat.mul_le_mul_right (t*x) h₁
    have hw := Nat.mul_le_mul h₂ hx
    exact False.elim (h.tie_lane_tall hr hs ht hl hj hx hc hn hm hu (by omega) (by omega))
  have hw := lane_small_prime ht (by omega)
  unfold LaneException at he
  unfold TieLane
  omega

theorem Prior.tie_lane_low (h : Prior n) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hl : 3≤r) (hi : r<s) (hj : s<t) (hx : 0<x)
    (hc : OddSupport r s t x) (hn : r*(s*(t*x))<n)
    (hm : a (2*(r*(s*(t*x))))=modulus (2*(r*(s*(t*x)))))
    (hu : a (r*(s*(t*x))-1)<2*Q 2 (r*(s*(t*x)))) (he : s≠5) :
    a (r*(t*x))<2*Q 2 (r*(s*x)) := by
  by_cases hv : 2*r≤s
  · exact tie_lane_drop hr hs ht hl hx hc hm hu hv
  obtain ⟨rfl,rfl,rfl⟩ : r=7 ∧ s=11 ∧ t=13 := by
    have hh := h.tie_lane hr hs ht hl hi hj hx hc hn hm hu
    unfold TieLane at hh
    omega
  have hh := h.tie_lane_pair hr hs ht hl hi hj hx hc hn hm hu
    (by omega : 1<80*x) (by omega) (by omega) (by omega) (by omega)
  exact Nat.lt_of_le_of_lt (term_mono (by omega)) hh

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_lane
#print axioms A211384Rounding.Prior.tie_lane_low
