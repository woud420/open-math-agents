import A211384Track22FixSeventeen

/-!
# Two copies of the quotient at scale seventeen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fix_seventeen_square (h : Prior n) (hx : 100≤x)
    (ht : 10000*x≤t) (hn : 34*t<n)
    (hx₁ : Q 2 x≤b) (hx₂ : Q 2 (17*x)≤b) (ht₁ : Q 2 t≤b)
    (ht₂ : Q 2 (17*t)≤b) : Q 17 x^2≤b^5*Q 17 t := by
  obtain ⟨z,hz,hz',hs⟩ := fix_seventeen_split hx hx₁
  have ha := h.fix_seventeen_low hx hz hz' (by omega) hx₂
  obtain ⟨u,hu,hv,hb⟩ := h.fix_seventeen_high (by omega : 1<3*z)
    (by omega) hn ht₁
  obtain ⟨k,hk,ho,h₁,h₂⟩ := odd_above (by omega : 0<5*z) (by omega : 0<t)
  have hp := h.row (by decide : 0<6) hk (by omega : 1<5*z) (.inr ho) (by omega)
  have hi := Nat.mul_le_mul hp (term_mono h₁)
  rw [quot] at hi
  have hi' := Nat.le_trans hi (term_mono (by omega : 6*(k*(5*z))≤u))
  have hj := Nat.mul_le_mul_left (Q 5 u) hi'
  rw [quot] at hj
  have hh := Nat.mul_le_mul_right (a (17*t)) ht₂
  rw [quot] at hh
  have hk : Q 6 (5*z)*Q 5 u≤b*Q 17 t := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
    rw [Nat.mul_comm (Q 6 (5*z)),Nat.mul_assoc,Nat.mul_assoc b,quot]
    exact Nat.le_trans hj (Nat.le_trans (term_mono (by omega)) hh)
  have he := Nat.pow_le_pow_left hs 2
  rw [Nat.mul_pow,Nat.mul_pow] at he
  have h₁ := Nat.mul_le_mul ha hb
  rw [Nat.mul_mul_mul_comm,←Nat.pow_two b] at h₁
  have h₂ := Nat.le_trans he (Nat.mul_le_mul_left _ (Nat.le_trans h₁ (Nat.mul_le_mul_left _ hk)))
  rw [←Nat.mul_assoc,←Nat.pow_add,←Nat.mul_assoc,←Nat.pow_succ] at h₂
  exact h₂

theorem Prior.fix_seventeen_balance (h : Prior n) (hq : IsPrime q) (hr : IsPrime r)
    (hh : 10000≤q) (hl : q<r)
    (hn : 2*(17*(q*r))<n) (hc : Q 2 (17*(q*r))≤b)
    (hm : a (17*(q*r))≤b*modulus (17*(q*r))) :
    Q 17 r≤b^6*Q 17 q ∧ Q 17 q≤b^6*Q 17 r := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := odd_grid_low h seventeenPrime hq hr (by decide) (by omega) hl hn hc
  have hi := Nat.mul_le_mul_right r hh
  have hj := Nat.mul_le_mul_left q (by omega : 10000≤r)
  rw [Nat.mul_comm q 10000] at hj
  have hx := Nat.le_trans (h.scale twoPrime (by omega : 1<q*r)
    (by decide : 0<17) (.inr (by decide)) hn) hc
  have he := h.fix_seventeen_square (by omega) hi (by omega) h₂ h₄ hx hc
  have hf := h.fix_seventeen_square (by omega) hj (by omega) h₁ h₃ hx hc
  rw [Nat.pow_two] at he hf
  have ha := three_upper seventeenPrime hq hr hm
  have hs := square_cancel (q_pos (by decide : 0<17) (by omega : 0<r)) he ha
  rw [Nat.mul_comm (Q 17 q)] at ha
  have hs' := square_cancel (q_pos (by decide : 0<17) (by omega : 0<q)) hf ha
  rw [←Nat.pow_succ] at hs hs'
  exact ⟨hs,hs'⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.fix_seventeen_square
#print axioms A211384Rounding.Prior.fix_seventeen_balance
