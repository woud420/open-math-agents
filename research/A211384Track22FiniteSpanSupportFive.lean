import A211384Track22FiniteSpanFifth

/-!
# A deletion bound for five odd prime factors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanFive (p r s t u x : Nat) :=
  ∀ j, IsPrime j → j≠p → j∣r*(s*(t*(u*x))) → j=r ∨ j=s ∨ j=t ∨ j=u

def spanFee (p r s t x : Nat) :=
  Q p (s*(t*x))*Q p (r*(t*x))*Q p (r*(s*x))*a (r*(s*(t*x)))

theorem span_delete_five (hp : IsPrime p)
    (hr : 1<r) (hs : 1<s) (ht : 1<t) (hu : 1<u) (hx : 0<x)
    (hc : SpanFive p r s t u x) :
    modulus (p*(r*(s*(t*(u*x))))) ≤ spanFee p r s t (u*x)*Q p (r*(s*(t*x))) := by
  have hp' := hp.large
  have hy := Nat.mul_pos (by omega : 0<u) hx
  have hv := Nat.mul_pos (by omega : 0<t) hy
  have hw := Nat.mul_pos (by omega : 0<s) hy
  have hz := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) hv)
  have h₁ := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s)
    (Nat.mul_pos (by omega : 0<t) hx))
  rw [←pitch hp.large hz,spanFee,Nat.mul_right_comm (_*_*_) (a (r*(s*(t*(u*x)))))]
  apply Nat.mul_le_mul_right
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (q_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<s) hv))
    (q_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<r) hv)))
    (q_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<r) hw))) (q_pos (by omega) h₁))
  apply Classical.byContradiction
  intro he
  obtain ⟨j,y,hp,ho,hz',hn⟩ := factor_missing hp hz he
  apply hn
  refine Nat.dvd_trans (residual_dvd ..) ?_
  rcases hc j hp ho ⟨y,hz'⟩ with rfl|rfl|rfl|rfl
  · rw [←Nat.mul_left_cancel (by omega : 0<j) hz']
    exact Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..))
      (Nat.dvd_mul_right ..)
  · rw [Nat.mul_left_comm r j] at hz'
    rw [←Nat.mul_left_cancel (by omega : 0<j) hz']
    exact Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..))
      (Nat.dvd_mul_right ..)
  · rw [Nat.mul_left_comm s j,Nat.mul_left_comm r j] at hz'
    rw [←Nat.mul_left_cancel (by omega : 0<j) hz']
    exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)
  rw [Nat.mul_left_comm t j,Nat.mul_left_comm s j,Nat.mul_left_comm r j] at hz'
  rw [←Nat.mul_left_cancel (by omega : 0<j) hz']
  exact Nat.dvd_mul_left ..

end A211384Rounding
#print axioms A211384Rounding.span_delete_five
