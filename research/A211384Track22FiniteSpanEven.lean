import A211384Track22FiniteSpanSplit

/-!
# Even indices with four distinct prime factors outside the smallest support
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem span_fee (hr : 1<r) (hs : 1<s) (ht : 1<t) (hx : 0<x)
    (hc : OddSupport r s t x) :
    K 2 (r*(s*(t*x))) ≤ Q 2 (s*(t*x))*Q 2 (r*(t*x))*Q 2 (r*(s*x)) := by
  have hv := Nat.mul_pos (by omega : 0<t) hx
  have hu := Nat.mul_pos (by omega : 0<s) hx
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos
    (q_pos (by decide : 0<2) (Nat.mul_pos (by omega : 0<s) hv))
    (q_pos (by decide : 0<2) (Nat.mul_pos (by omega : 0<r) hv)))
    (q_pos (by decide : 0<2) (Nat.mul_pos (by omega : 0<r) hu)))
  apply Classical.byContradiction
  intro he
  have hz := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) hv)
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

theorem Prior.span_even (h : Prior n) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hl : 3≤r) (hi : r<s) (hj : s<t) (hw : 11≤t) (hx : 0<x)
    (hc : OddSupport r s t x)
    (hd : 2*(r*(s*(t*x)))≤2*u) (he : 5*(2*(r*(s*(t*x))))≤6*v) (hn : v<n) :
    2*(r*(s*(t*x)))*modulus (2*(r*(s*(t*x))))≤a u*a v := by
  have hz := Nat.mul_le_mul hl (Nat.mul_le_mul (by omega : 4≤s) (Nat.mul_le_mul hw hx))
  apply Nat.le_of_not_lt
  intro hv
  have hh := h.span_odd hr hs ht hl hi hj hw hx he hn (small_large (by omega) hd he hv)
  have hu := Nat.le_trans (Nat.mul_le_mul_right _ (span_fee hr.large hs.large ht.large hx hc)) hh
  rw [←pitch (by decide : 1<2) (by omega : 0<r*(s*(t*x)))] at hv
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.mul_le_mul (term_mono (by omega : r*(s*(t*x))≤u)) hu)) hv

end A211384Rounding
#print axioms A211384Rounding.span_fee
#print axioms A211384Rounding.Prior.span_even
