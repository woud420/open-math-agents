import A211384Track22TriBracket

/-!
# Three alternatives for the gain at the largest pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {D E : Nat}

inductive TriGain (y b D E : Nat) : Prop where
  | one (z : Nat) (hz : 1<z) (hl : z≤y) (hg : (D*E)^2≤b^5*Q 3 z)
  | two (z w : Nat) (hz : 1<z) (hl : z≤y) (hw : 1<w) (ht : w≤y)
      (hg : D^4≤b^5*Q 3 z) (hf : E^4≤b^3*Q 5 w)
  | narrow (z : Nat) (hz : 1<z) (hl : z≤y) (hg : (D*E)^12≤b^30*(Q 5 z)^5)

theorem tri_close_cost (hb : 0<b)
    (h₁ : E^2*D^4≤b^2*b^4*w) (h₂ : E^2*E≤b^2*1*w) :
    (D*E)^12≤b^30*w^5 := by
  have hi := Nat.mul_le_mul (Nat.pow_le_pow_left h₁ 3) (Nat.pow_le_pow_left h₂ 2)
  rw [Nat.mul_one,←Nat.pow_add b,←Nat.pow_succ, Nat.mul_pow (E^2),
    Nat.mul_pow (b^(2+4)),Nat.mul_pow (b^2),←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,
    ←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm (E^(2*3)),Nat.mul_assoc (D^(4*3)),←Nat.pow_add E,
    Nat.mul_mul_mul_comm,←Nat.pow_add b,←Nat.pow_add w] at hi
  rw [Nat.mul_pow]
  exact Nat.le_trans hi (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by decide)))

theorem Prior.tri_narrow (h : Prior n)
    (hd : 1<d) (hx : 1000*d≤w) (hh : 10000≤w) (hl : 21*w≤10*x)
    (ht : 10*x≤t) (hy : 2*t≤y) (hw : 40*y≤(y-2*t)*x) (hn : 4*y<n)
    (hc : Q 2 w≤b) (hf : Q 2 x≤b) (ha : Q 2 t≤b) (hb : Q 2 y≤b)
    (hi : 1<i) (hj : 1000*i≤t) (hv : 10*y≤21*t) :
    TriGain y b (Q 2 d) (Q 2 i) := by
  obtain ⟨z,hz,he,hg⟩ := h.tri_bracket hi hj hy hv hn ha hb
  have h₁ := h.tri_close_left hd hx hh hl ht hy hw (by omega) hc hf
  have h₂ := h.tri_middle hi hj hy (by omega)
  have h₃ := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2) (by omega : 0<t)) ha
  exact .narrow z hz he (tri_close_cost h₃ (hg _ _ h₁) (hg _ 1 (by rw [Nat.one_mul];exact h₂)))

theorem tri_one (h : D≤E) (hg : ∃ z, 1<z ∧ z≤y ∧ E^4≤b^5*Q 3 z) : TriGain y b D E := by
  obtain ⟨z,hz,hl,he⟩ := hg
  have hi := Nat.pow_le_pow_left (Nat.mul_le_mul_right E h) 2
  rw [←Nat.pow_two E,←Nat.pow_mul] at hi
  exact .one z hz hl (Nat.le_trans hi he)

end A211384Rounding
#print axioms A211384Rounding.tri_close_cost
#print axioms A211384Rounding.Prior.tri_narrow
#print axioms A211384Rounding.tri_one
