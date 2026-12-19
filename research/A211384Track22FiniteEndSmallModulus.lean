import A211384Track22FiniteEndSmallRise

/-!
# An earlier large modulus on a short interval
-/
namespace A211384Rounding

variable {x n i j b c : Nat}

theorem small_linear (hi : 2≤ i) (hj : i≤j)
    (he : ∀ d, i<d → d≤j → b*modulus d≤c) :
    b*a j ≤ b*a i+(j-i)*c := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hg : i≤j
    · have h₁ := ih hg fun d hd hl => he d hd (by omega)
      have h₂ := Nat.mul_le_mul_left b (step_le (by omega : 3≤j+1))
      rw [Nat.add_sub_cancel,Nat.mul_add] at h₂
      rw [show j+1-i=j-i+1 by omega, Nat.succ_mul]
      have := he (j+1) (by omega) (by omega)
      omega
    rw [show j+1=i by omega]
    omega

theorem small_modulus (hi : 2≤ i) (hj : i≤j) (hb : 6≤b) (hh : 3*(j-i)≤ i)
    (hr : b*a i<2*a j) :
    ∃ d, i<d ∧ d≤j ∧ b*a i<d*modulus d := by
  apply Classical.byContradiction
  intro he
  have hu := small_linear hi hj (b:=i) (c:=b*a i) fun d hd hl =>
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hd)) (Nat.le_of_not_lt fun hv =>
      he ⟨d,hd,hl,hv⟩)
  have hv := Nat.mul_le_mul_right (b*a i) hh
  rw [Nat.mul_assoc] at hv
  have hw := Nat.mul_le_mul_left i (Nat.mul_le_mul_right (a i) hb)
  rw [Nat.mul_left_comm i 6] at hw
  have ha := Nat.mul_lt_mul_of_pos_left hr (by omega : 0 < i)
  rw [Nat.mul_left_comm i 2] at ha
  omega

theorem small_thirty_modulus (hx : 0<x) (hc : ThreePrimesOnly 2 3 5 x)
    (hm : a (2*(30*x))=modulus (2*(30*x)))
    (hu : a (30*x-1)<2*Q 2 (30*x)) :
    ∃ d, 10*x<d ∧ d≤12*x ∧ a (6*x)*a (10*x)<d*modulus d := by
  exact small_modulus (by omega) (by omega)
    (Nat.le_trans (by decide : 6≤a 4) (term_mono (by omega))) (by omega)
    (small_thirty_rise hx hc hm hu)

theorem Prior.small_105_modulus (h : Prior n) (hx : 0<x) (hn : 105*x<n)
    (hc : ThreePrimesOnly 3 5 7 x) (hh : 2*a (105*x-1)<a (105*x))
    (hm : a (2*(105*x))=modulus (2*(105*x)))
    (hu : a (105*x-1)<2*Q 2 (105*x)) :
    ∃ d, 14*x<d ∧ d≤15*x ∧ a (10*x)*a (14*x)<d*modulus d := by
  have hr := h.small_105_rise hx hn hc hh hm hu
  exact small_modulus (by omega) (by omega)
    (Nat.le_trans (by decide : 6≤a 4) (term_mono (by omega))) (by omega)
    (by omega)

end A211384Rounding
#print axioms A211384Rounding.small_linear
#print axioms A211384Rounding.small_modulus
#print axioms A211384Rounding.small_thirty_modulus
#print axioms A211384Rounding.Prior.small_105_modulus
