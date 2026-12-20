import A211384Track22FiniteSpanTwo

/-!
# A short rectangle for the first and last deletions
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_edge (h : Prior n) (hp : 3≤p) (hi : p<r) (hj : r<s)
    (hk : r+2≤t) (ht : ¬2∣t) (hx : 0<x)
    (hl : p*r≤(p-1)*t) (hn : p*(r*(s*(t*x)))≤n) :
    a (r*(s*(t*x)))*a (p*(r*(s*x))) ≤ a (p*(r*(s*(t*x)))-1)*a (s*(t*x)) := by
  by_cases hh : t≤r*(s*x)
  · have h₁ := Nat.mul_pos (by omega : 0<s) hx
    have h₂ := Nat.le_mul_of_pos_right r h₁
    have h₃ : t*r≤(t-2)*t := by
      rw [Nat.mul_comm _ t]
      exact Nat.mul_le_mul_left _ (by omega)
    have h₄ : t*(r*(s*x))≤(t-2)*(s*(t*x)) := by
      rw [Nat.mul_left_comm s t]
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (s*x) h₃
    have h₅ : p*(r*(s*x))≤(p-1)*(s*(t*x)) := by
      rw [Nat.mul_left_comm s t]
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (s*x) hl
    have hu := h.span_two (by omega : 1<p) (by omega) ht hh (by omega) h₄ h₅
      (by rw [Nat.mul_left_comm t r,Nat.mul_left_comm t s];exact hn)
    rwa [Nat.mul_left_comm t r,Nat.mul_left_comm t s] at hu
  have hu := Nat.le_mul_of_pos_right s hx
  have h₁ := Nat.mul_le_mul_left p (Nat.le_of_not_ge hh)
  exact Nat.mul_le_mul (term_mono (by
    have h₂ := Nat.mul_pos (by omega : 0<r)
      (Nat.mul_pos (by omega : 0<s) (Nat.mul_pos (by omega : 0<t) hx))
    have h₃ := Nat.mul_le_mul_right (r*(s*(t*x))) hp
    omega)) (term_mono (Nat.le_trans h₁ (by
      rw [Nat.mul_left_comm s t,Nat.mul_comm p t]
      exact Nat.mul_le_mul_left t (by omega))))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_edge
