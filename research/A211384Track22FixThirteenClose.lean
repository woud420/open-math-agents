import A211384Track22FixThirteenAway

/-!
# The transfer at a ratio between two and three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fix_thirteen_close (h : Prior n) (hq : IsPrime q) (hr : IsPrime r)
    (hh : 10000≤q) (hl : 2*q+3≤r) (hk : r≤3*q)
    (hn : 2*(13*(q*r))<n) (hc : Q 2 (13*(q*r))≤b)
    (hm : a (13*(q*r))≤b*modulus (13*(q*r))) : a r≤b^9*a q := by
  obtain ⟨h₁,_,_,h₄⟩ := odd_grid_low h thirteenPrime hq hr (by decide) (by omega)
    (by omega) hn hc
  have hs := (h.fix_thirteen_balance hq hr hh (by omega) hn hc hm).1
  let u := max ((13*q+8)/9) ((r+1)/2)
  let v := (18*u+14)/15
  have hu : 13*q≤9*u ∧ r≤2*u ∧ (9*u≤13*q+8 ∨ 2*u≤r+1) := by unfold u;omega
  have hv : 18*u≤15*v ∧ 15*v≤18*u+14 := by unfold v;omega
  have hj := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have ha := h.close_one (by omega : 1<u) (by omega) (by omega : r≤2*u)
    (by decide : 0<9) (by decide) (by omega) h₁
  have hb := h.close_one (by omega : 1<v) (by omega) (by omega : r≤2*v)
    (by decide : 0<15) (by decide) (by omega) h₁
  have hd := tri_disjoint hu.1 (by omega : 2*(9*u)≤15*v) (by omega : 15*v≤13*r)
  have he := Nat.mul_le_mul_right (a (13*r)) h₄
  rw [quot] at he
  have hm' := Nat.mul_le_mul hb ha
  rw [Nat.mul_mul_mul_comm] at hm'
  have hi := Nat.mul_le_mul_right (a (13*q)) hm'
  rw [Nat.mul_right_comm (Q 2 (15*v)*Q 2 (9*u))] at hi
  have hf := Nat.le_trans hi (Nat.mul_le_mul_right _ (Nat.le_trans hd he))
  have hg := Nat.mul_le_mul_right (a r) hs
  rw [quot] at hg
  have hk' := Nat.le_trans hf (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg))
  rw [←quot 13 q] at hk'
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive (by omega : 0<r))
    (Nat.mul_pos (q_pos (by decide : 0<13) (by omega : 0<q)) (positive (by omega : 0<q))))
  apply Nat.le_trans _ (Nat.le_trans hk' _)
  · exact Nat.le_of_eq (by ac_rfl)
  rw [Nat.pow_succ b 8,Nat.pow_succ b 7,Nat.pow_succ b 6]
  exact Nat.le_of_eq (by ac_rfl)

theorem Prior.fix_thirteen_limit (h : Prior n) (hq : IsPrime q) (hr : IsPrime r)
    (hh : 10000≤q) (hl : 2*q+3≤r) (hk : r≤3*q)
    (hn : 2*(13*(q*r))<n) (hc : Q 2 (13*(q*r))≤b)
    (hm : a (13*(q*r))≤b*modulus (13*(q*r))) : Q 3 q≤b^10 := by
  obtain ⟨_,h₂,_,_⟩ := odd_grid_low h thirteenPrime hq hr (by decide) (by omega)
    (by omega) hn hc
  have hu := h.fix_thirteen_close hq hr hh hl hk hn hc hm
  have ha := Nat.mul_le_mul_right (a r) h₂
  rw [quot] at ha
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
  rw [quot,Nat.pow_succ' (m:=b) (n:=9),Nat.mul_assoc]
  exact Nat.le_trans (term_mono (by omega : 3*q≤2*r))
    (Nat.le_trans ha (Nat.mul_le_mul_left _ hu))

end A211384Rounding
#print axioms A211384Rounding.Prior.fix_thirteen_close
#print axioms A211384Rounding.Prior.fix_thirteen_limit
