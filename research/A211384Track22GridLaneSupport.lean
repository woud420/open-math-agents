import A211384Track22GridLaneAll

/-!
# A pointwise bound with three odd primes and arbitrary powers of two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OddSupport (r s t x : Nat) :=
  ∀ p, IsPrime p → p≠2 → p∣r*(s*(t*x)) → p=r ∨ p=s ∨ p=t

theorem lane_fee (hr : 1<r) (hs : 1<s) (ht : 1<t) (hx : 0<x)
    (hc : OddSupport r s t x)
    (hm : a (2*(r*(s*(t*x))))=modulus (2*(r*(s*(t*x))))) :
    Q 2 (r*(s*(t*x))) ∣ Q 2 (s*(t*x))*Q 2 (r*(t*x))*Q 2 (r*(s*x)) := by
  rw [reset_quotient hm]
  apply Classical.byContradiction
  intro he
  have hz := Nat.mul_pos (by omega : 0<r)
    (Nat.mul_pos (by omega : 0<s) (Nat.mul_pos (by omega : 0<t) hx))
  obtain ⟨p,y,hp,ho,hz',hn⟩ := factor_missing twoPrime hz he
  apply hn
  refine Nat.dvd_trans (residual_dvd ..) ?_
  rcases hc p hp ho ⟨y,hz'⟩ with rfl|rfl|rfl
  · rw [←Nat.mul_left_cancel (by omega : 0<p) hz']
    exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)
  · rw [Nat.mul_left_comm r p] at hz'
    rw [←Nat.mul_left_cancel (by omega : 0<p) hz']
    exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)
  rw [Nat.mul_left_comm s p,Nat.mul_left_comm r p] at hz'
  rw [←Nat.mul_left_cancel (by omega : 0<p) hz']
  exact Nat.dvd_mul_left ..

theorem Prior.lane_bound (h : Prior n) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hl : 3≤r) (hi : r<s) (hj : s<t) (hx : 0<x)
    (hc : OddSupport r s t x)
    (hn : r*(s*(t*x))<n) (hm : a (2*(r*(s*(t*x))))=modulus (2*(r*(s*(t*x)))))
    (he : ¬LaneException r s t) :
    Q 2 (r*(s*(t*x)))*a (r*(s*x)) ≤ a (r*(s*(t*x))-1) := by
  have hv := Nat.mul_pos (by omega : 0<t) hx
  have hu := Nat.mul_pos (by omega : 0<s) hx
  have hh := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos
    (q_pos (by decide : 0<2) (Nat.mul_pos (by omega : 0<s) hv))
    (q_pos (by decide : 0<2) (Nat.mul_pos (by omega : 0<r) hv)))
    (q_pos (by decide : 0<2) (Nat.mul_pos (by omega : 0<r) hu)))
    (lane_fee hr.large hs.large ht.large hx hc hm)
  have ha := Nat.mul_le_mul_left r (Nat.mul_le_mul_right x (Nat.le_of_lt hj))
  have hb := Nat.mul_le_mul_right (t*x) (Nat.le_of_lt hi)
  rcases h.lane_product hr.large hs.large ht.large hx hn (lanes_odd hr hs ht hl hi hj he)
      with hd|hd|hd
  · exact Nat.le_trans (Nat.mul_le_mul_right _ hh) hd
  · exact Nat.le_trans (Nat.mul_le_mul hh (term_mono ha)) hd
  exact Nat.le_trans (Nat.mul_le_mul hh (term_mono (Nat.le_trans ha hb))) hd

end A211384Rounding
#print axioms A211384Rounding.lane_fee
#print axioms A211384Rounding.Prior.lane_bound
