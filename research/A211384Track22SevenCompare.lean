import A211384Track22CloseRatio

/-!
# A comparison required at any large jump at 7qr
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem fourth_bound (hd : d*d*(d*d)≤b*b*u)
    (hu : u≤b*(v*w)) (hw : w≤b*(d*d))
    (hp : 0<d) : d*d≤b^4*v := by
  have hh := Nat.mul_le_mul_left (b*b) hu
  have hk := Nat.le_trans hd hh
  have ht := Nat.le_trans hk (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left v hw)))
  have h₁ : d*d≤b^4*v := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hp)
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_two]
    exact Nat.le_trans ht (Nat.le_of_eq (by ac_rfl))
  exact h₁

theorem Prior.seven_balance (h : Prior n) (hq : IsPrime q) (hr : IsPrime r)
    (hh : 320≤q) (hl : q<r) (hn : 2*(7*(q*r))<n) (hc : Q 2 (7*(q*r))≤b)
    (hm : a (7*(q*r))≤b*modulus (7*(q*r))) :
    Q 7 r≤b^5*Q 7 q ∧ Q 7 q≤b^5*Q 7 r ∧
      Q 2 (2*r)*Q 2 (2*r)≤b^4*Q 7 q := by
  obtain ⟨h₁,h₂,_,_⟩ := odd_grid_low h sevenPrime hq hr (by decide) (by omega) hl hn hc
  have hi := Nat.mul_le_mul_right r hh
  have hj := h.scale twoPrime (by omega : 1<q*r) (by decide : 0<7)
    (.inr (by decide)) hn
  have ho := Nat.le_trans hj hc
  have ha := h.seven_far (by omega : 1<r) hi hn h₂ ho hc
  have hb := h.seven_far (by omega : 1<q) (by omega : 320*q≤q*r) hn h₁ ho hc
  have ht := three_upper sevenPrime hq hr hm
  have hv := square_cancel (q_pos (by decide : 0<7) (by omega : 0<r)) ha ht
  rw [Nat.mul_comm (Q 7 q)] at ht
  have hw := square_cancel (q_pos (by decide : 0<7) (by omega : 0<q)) hb ht
  rw [←Nat.pow_succ] at hv hw
  refine ⟨hv,hw,?_⟩
  let d := max (Q 2 (2*r)) (Q 2 (4*r))
  have hd : d*d*(d*d)≤b*b*Q 7 (q*r) := by
    unfold d
    rcases Nat.le_total (Q 2 (2*r)) (Q 2 (4*r)) with he|he
    · rw [Nat.max_eq_right he]
      exact h.seven_gain (by omega) (by omega) hn ho hc
    rw [Nat.max_eq_left he]
    exact h.seven_gain (by omega) (by omega) hn ho hc
  have hw' := bound_seven (by omega : 1<r) h₂ (Nat.le_max_left _ (Q 2 (4*r)))
    (Nat.le_max_right ..)
  have hh' : Q 2 (2*r)≤d := Nat.le_max_left ..
  have hp := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2) (by omega : 0<2*r)) hh'
  rw [Nat.mul_comm (Q 7 r)] at ht
  exact Nat.le_trans (Nat.mul_le_mul hh' hh') (fourth_bound hd ht hw' hp)

end A211384Rounding
#print axioms A211384Rounding.fourth_bound
#print axioms A211384Rounding.Prior.seven_balance
