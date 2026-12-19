import A211384Track22FixThirteen

/-!
# Scaling two fivefold quotients to bound the square at scale thirteen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fix_thirteen_square (h : Prior n) (hx : 100≤x)
    (ht : 10000*x≤t) (hn : 26*t<n)
    (hx₁ : Q 2 x≤b) (hx₂ : Q 2 (13*x)≤b) (ht₁ : Q 2 t≤b)
    (ht₂ : Q 2 (13*t)≤b) : Q 13 x^2≤b^5*Q 13 t := by
  obtain ⟨z,hz,hz',hs⟩ := fix_thirteen_split hx hx₁
  have ha := h.fix_thirteen_low hx hz hz' (by omega) hx₂
  obtain ⟨u,hu,hv,hb⟩ := h.fix_thirteen_high (by omega : 1<3*z)
    (by omega) hn ht₁
  have hi := h.tri_move (by decide : 0<5) (by decide) (by omega : 1<5*z)
    (by omega : 0<t) (by omega : 5*(t+5*z)≤u) (by omega)
  have hj := Nat.mul_le_mul_left (Q 5 u) hi
  rw [quot] at hj
  have hh := Nat.mul_le_mul_right (a (13*t)) ht₂
  rw [quot] at hh
  have hk : Q 5 (5*z)*Q 5 u≤b*Q 13 t := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
    rw [Nat.mul_comm (Q 5 (5*z)),Nat.mul_assoc,Nat.mul_assoc b,quot]
    exact Nat.le_trans hj (Nat.le_trans (term_mono (by omega)) hh)
  have he := Nat.pow_le_pow_left hs 2
  rw [Nat.mul_pow,Nat.mul_pow] at he
  have h₁ := Nat.mul_le_mul ha hb
  rw [Nat.mul_mul_mul_comm,←Nat.pow_two b] at h₁
  have h₂ := Nat.le_trans he (Nat.mul_le_mul_left _ (Nat.le_trans h₁ (Nat.mul_le_mul_left _ hk)))
  rw [←Nat.mul_assoc,←Nat.pow_add,←Nat.mul_assoc,←Nat.pow_succ] at h₂
  exact h₂

theorem Prior.fix_thirteen_balance (h : Prior n) (hq : IsPrime q) (hr : IsPrime r)
    (hh : 10000≤q) (hl : q<r)
    (hn : 2*(13*(q*r))<n) (hc : Q 2 (13*(q*r))≤b)
    (hm : a (13*(q*r))≤b*modulus (13*(q*r))) :
    Q 13 r≤b^6*Q 13 q ∧ Q 13 q≤b^6*Q 13 r := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := odd_grid_low h thirteenPrime hq hr (by decide) (by omega) hl hn hc
  have hi := Nat.mul_le_mul_right r hh
  have hj := Nat.mul_le_mul_left q (by omega : 10000≤r)
  rw [Nat.mul_comm q 10000] at hj
  have hx := Nat.le_trans (h.scale twoPrime (by omega : 1<q*r)
    (by decide : 0<13) (.inr (by decide)) hn) hc
  have he := h.fix_thirteen_square (by omega) hi (by omega) h₂ h₄ hx hc
  have hf := h.fix_thirteen_square (by omega) hj (by omega) h₁ h₃ hx hc
  rw [Nat.pow_two] at he hf
  have ha := three_upper thirteenPrime hq hr hm
  have hs := square_cancel (q_pos (by decide : 0<13) (by omega : 0<r)) he ha
  rw [Nat.mul_comm (Q 13 q)] at ha
  have hs' := square_cancel (q_pos (by decide : 0<13) (by omega : 0<q)) hf ha
  rw [←Nat.pow_succ] at hs hs'
  exact ⟨hs,hs'⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.fix_thirteen_square
#print axioms A211384Rounding.Prior.fix_thirteen_balance
