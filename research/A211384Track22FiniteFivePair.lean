import A211384Track22FiniteFiveEven

/-!
# Two earlier bounds for four doubling quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.five_pair (h : Prior n) (hr : 1<r) (hs : r<s) (hx : 0<x)
    (hi : 4*(s*x)+6≤v) (hv : 6*(r*x)≤v)
    (hn : v<n) :
    Q 2 (s*x)*Q 2 (r*x)*a (r*x)≤a v := by
  let w := max (r*x) ((2*(s*x)+2)/3)
  have h₁ := Nat.mul_le_mul_right x (Nat.le_of_lt hs)
  have h₂ := Nat.lt_of_lt_of_le hr (Nat.le_mul_of_pos_right _ hx)
  have hw : r*x≤w ∧ w≤s*x ∧ 2*(s*x)≤3*w ∧ 6*w≤v := by unfold w;omega
  have h₃ := h.product (by decide : 0<2) (by decide : 0<3)
    (by omega : 1<w) (.inr (by decide)) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<s*x))
  rw [Nat.mul_assoc (Q ..) (Q ..),quot,Nat.mul_right_comm,quot,Nat.mul_comm (a (2*(s*x)))]
  exact Nat.le_trans (Nat.mul_le_mul (term_mono (by omega)) (term_mono hw.2.2.1))
    (Nat.le_trans h₃ (Nat.mul_le_mul (term_mono (by omega)) (term_mono hw.2.1)))

theorem Prior.five_pair_left (h : Prior n) (hr : 5≤r) (ht : 13≤t) (hu : 2*r≤t ∨ 9≤r) (hi : r<t)
    (hx : 6≤x) (hd : 2*(r*(t*x))≤420*y) (hn : 420*y<n) :
    Q 2 (t*x)*Q 2 (r*x)*a (r*x)≤a (105*y) := by
  have hh := Nat.mul_le_mul_right (t*x) hr
  by_cases he : 2*r≤t
  · exact even_pair_separate he (by omega)
  have h₁ := Nat.mul_le_mul_right (t*x) (by omega : 9≤r)
  have h₂ := Nat.mul_le_mul_right (r*x) (by omega : 13≤t)
  rw [Nat.mul_left_comm t r] at h₂
  have h₃ := Nat.mul_le_mul ht hx
  by_cases hh : 2*t≤3*r
  · exact h.even_pair_middle (by omega) hi (by omega) (by omega) hh (by omega)
  exact h.five_pair (by omega) hi (by omega) (by omega) (by omega) (by omega)

theorem Prior.five_pair_right (h : Prior n) (hu : 11≤u)
    (hl : 3≤s) (hi : s<u) (hx : 6≤x) (hd : 2*(s*(u*x))≤420*y) (hn : 420*y<n) :
    Q 2 (u*x)*Q 2 (s*x)*a (s*x)≤a (165*y) := by
  have hh := Nat.mul_le_mul_right (u*x) hl
  by_cases he : 2*s≤u
  · exact even_pair_separate he (by omega)
  have h₁ := Nat.mul_le_mul_right (u*x) (by omega : 6≤s)
  have h₂ := Nat.mul_le_mul_right (s*x) hu
  rw [Nat.mul_left_comm u s] at h₂
  have h₃ := Nat.mul_le_mul hu hx
  exact h.five_pair (by omega) hi (by omega) (by omega) (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.five_pair
#print axioms A211384Rounding.Prior.five_pair_left
#print axioms A211384Rounding.Prior.five_pair_right
