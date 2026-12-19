import A211384Track22FixSeventeenAway

/-!
# Transferring the seventeen case to a nearby prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fix_seventeen_close (h : Prior n) (hq : IsPrime q) (hr : IsPrime r)
    (hh : 10000≤q) (hl : 2*q+3≤r) (hk : r≤3*q)
    (hn : 2*(17*(q*r))<n) (hc : Q 2 (17*(q*r))≤b)
    (hm : a (17*(q*r))≤b*modulus (17*(q*r))) : a r≤b^9*a q := by
  obtain ⟨h₁,_,_,h₄⟩ := odd_grid_low h seventeenPrime hq hr (by decide) (by omega)
    (by omega) hn hc
  have hs := (h.fix_seventeen_balance hq hr hh (by omega) hn hc hm).1
  let u := max ((17*q+10)/11) ((r+1)/2)
  let v := (22*u+18)/19
  have hu : 17*q≤11*u ∧ r≤2*u ∧ (11*u≤17*q+10 ∨ 2*u≤r+1) := by unfold u;omega
  have hv : 22*u≤19*v ∧ 19*v≤22*u+18 := by unfold v;omega
  have hj := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have ha := h.close_one (by omega : 1<u) (by omega) (by omega : r≤2*u)
    (by decide : 0<11) (by decide) (by omega) h₁
  have hb := h.close_one (by omega : 1<v) (by omega) (by omega : r≤2*v)
    (by decide : 0<19) (by decide) (by omega) h₁
  have hd := tri_disjoint hu.1 (by omega : 2*(11*u)≤19*v) (by omega : 19*v≤17*r)
  have he := Nat.mul_le_mul_right (a (17*r)) h₄
  rw [quot] at he
  have hm' := Nat.mul_le_mul hb ha
  rw [Nat.mul_mul_mul_comm] at hm'
  have hi := Nat.mul_le_mul_right (a (17*q)) hm'
  rw [Nat.mul_right_comm (Q 2 (19*v)*Q 2 (11*u))] at hi
  have hf := Nat.le_trans hi (Nat.mul_le_mul_right _ (Nat.le_trans hd he))
  have hg := Nat.mul_le_mul_right (a r) hs
  rw [quot] at hg
  have hk' := Nat.le_trans hf (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg))
  rw [←quot 17 q] at hk'
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive (by omega : 0<r))
    (Nat.mul_pos (q_pos (by decide : 0<17) (by omega : 0<q)) (positive (by omega : 0<q))))
  apply Nat.le_trans _ (Nat.le_trans hk' _)
  · exact Nat.le_of_eq (by ac_rfl)
  rw [Nat.pow_succ b 8,Nat.pow_succ b 7,Nat.pow_succ b 6]
  exact Nat.le_of_eq (by ac_rfl)

theorem Prior.fix_seventeen_limit (h : Prior n) (hq : IsPrime q) (hr : IsPrime r)
    (hh : 10000≤q) (hl : 2*q+3≤r) (hk : r≤3*q)
    (hn : 2*(17*(q*r))<n) (hc : Q 2 (17*(q*r))≤b)
    (hm : a (17*(q*r))≤b*modulus (17*(q*r))) : Q 3 q≤b^10 := by
  obtain ⟨_,h₂,_,_⟩ := odd_grid_low h seventeenPrime hq hr (by decide) (by omega)
    (by omega) hn hc
  have hu := h.fix_seventeen_close hq hr hh hl hk hn hc hm
  have ha := Nat.mul_le_mul_right (a r) h₂
  rw [quot] at ha
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
  rw [quot,Nat.pow_succ' (m:=b) (n:=9),Nat.mul_assoc]
  exact Nat.le_trans (term_mono (by omega : 3*q≤2*r))
    (Nat.le_trans ha (Nat.mul_le_mul_left _ hu))

end A211384Rounding
#print axioms A211384Rounding.Prior.fix_seventeen_close
#print axioms A211384Rounding.Prior.fix_seventeen_limit
