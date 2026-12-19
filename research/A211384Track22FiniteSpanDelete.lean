import A211384Track22FiniteSpanLast

/-!
# Three quotients covering the four-prime modulus
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanSupport (p r s t x : Nat) :=
  ∀ j, IsPrime j → j≠p → j∣r*(s*(t*x)) → j=r ∨ j=s ∨ j=t

theorem span_delete (hp : IsPrime p) (hr : 1<r) (hs : 1<s) (ht : 1<t) (hx : 0<x)
    (hc : SpanSupport p r s t x) :
    K p (r*(s*(t*x))) ≤ Q p (s*(t*x))*Q p (r*(t*x))*Q p (r*(s*x)) := by
  have hp' := hp.large
  have hv := Nat.mul_pos (by omega : 0<t) hx
  have hu := Nat.mul_pos (by omega : 0<s) hx
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos
    (q_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<s) hv))
    (q_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<r) hv)))
    (q_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<r) hu)))
  apply Classical.byContradiction
  intro he
  have hz := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) hv)
  obtain ⟨j,y,hp,ho,hz',hn⟩ := factor_missing hp hz he
  apply hn
  refine Nat.dvd_trans (residual_dvd ..) ?_
  rcases hc j hp ho ⟨y,hz'⟩ with rfl|rfl|rfl
  · rw [←Nat.mul_left_cancel (by omega : 0<j) hz']
    exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)
  · rw [Nat.mul_left_comm r j] at hz'
    rw [←Nat.mul_left_cancel (by omega : 0<j) hz']
    exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)
  rw [Nat.mul_left_comm s j,Nat.mul_left_comm r j] at hz'
  rw [←Nat.mul_left_cancel (by omega : 0<j) hz']
  exact Nat.dvd_mul_left ..

theorem span_four (hp : IsPrime p) (hr : 1<r) (hs : 1<s) (ht : 1<t) (hx : 0<x)
    (hc : SpanSupport p r s t x) :
    modulus (p*(r*(s*(t*x))))*a (r*(t*x))*a (s*(t*x)) ≤
      a (r*(s*(t*x)))*a (p*(r*(t*x)))*a (p*(s*(t*x)))*Q p (r*(s*x)) := by
  have hz := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s)
    (Nat.mul_pos (by omega : 0<t) hx))
  rw [←pitch hp.large hz,←quot p (r*(t*x)),←quot p (s*(t*x))]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (span_delete hp hr hs ht hx hc))))
  exact Nat.le_of_eq (by ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.span_delete
#print axioms A211384Rounding.span_four
