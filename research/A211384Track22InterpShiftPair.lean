import A211384Track22InterpShiftMirror

/-!
# Two disjoint witnesses unless a step just below the square is large
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem shift_one (hx : b+2≤x+1) (hb : 0<b) (hj : (b+1)^j*a x<b^j*a (x+j)) :
    ∃ i, x<i ∧ i≤x+j ∧ (b+1)*a (i-1)<b*a i ∧ ¬IsPrime i ∧ multiplier i≤b := by
  apply Classical.byContradiction
  intro he
  exact Nat.not_le_of_lt hj (shift_chain b (b+1) x j (fun i hl hu=>Nat.le_of_not_lt
    (fun hh=>he ⟨i,hl,hu,hh,shift_small (by omega) hh hb⟩)))

theorem shift_both (ha : 2*a y*a x<a z*a d) (hb : 8*a z≤9*a y) :
    16*a x<9*a d := by
  have hg := Nat.mul_lt_mul_of_pos_left ha (by decide : 0<8)
  rw [←Nat.mul_assoc 8,←Nat.mul_assoc 8 (a z),←Nat.mul_assoc 8] at hg
  have hh := Nat.lt_of_lt_of_le hg (Nat.mul_le_mul_right _ hb)
  rw [Nat.mul_comm (8*2),Nat.mul_assoc,Nat.mul_comm 9,Nat.mul_assoc (a y)] at hh
  exact Nat.lt_of_mul_lt_mul_left hh

theorem Prior.shift_pair (h : Prior n) (hr : IsPrime r) (hl : 41≤r)
    (hn : 2*(r*r)<n) (hh : 2*a (2*(r*r)-1)<a (2*(r*r))) :
    (∃ i, r*r-4<i ∧ i<r*r ∧ 33*a (i-1)<32*a i ∧ ¬IsPrime i ∧ multiplier i≤32) ∨
    (∃ i, r<i ∧ i≤r+2 ∧ 4*a (i-1)<3*a i ∧ ¬IsPrime i ∧ multiplier i≤3) ∧
    (∃ i, 2*r-4<i ∧ i<2*r ∧ 11*a (i-1)<10*a i ∧ ¬IsPrime i ∧ multiplier i≤10) := by
  have h₀ := Nat.mul_le_mul_right r hl
  by_cases hi : 33^3*a (r*r-4)<32^3*a (r*r-1)
  · rw [show r*r-1=r*r-4+3 by omega] at hi
    obtain ⟨i,hi,hj,hv⟩ := shift_one (by omega : 32+2≤r*r-4+1) (by decide) hi
    exact .inl ⟨i,hi,by omega,hv⟩
  have hs := square_control hr (by omega) (by decide : 0<40) hl
  have hv : 8*a (r*r)≤9*a (r*r-4) := by omega
  have ha := shift_both (h.binary_square hr (by omega) hn hh).2 hv
  have hb := shift_both (h.binary_left hr (by omega) hn hh) hv
  have ht := (h.binary_price hr hl hn hh).2
  have hw : 11^3*a (2*r-4)<10^3*a (2*r-4+3) := by
    rw [show 2*r-4+3=2*r-1 by omega]
    omega
  obtain ⟨i,hi,hj,he⟩ := shift_one (by omega : 10+2≤2*r-4+1) (by decide) hw
  exact .inr ⟨shift_one (by omega : 3+2≤r+1) (by decide) (j:=2) ha,
    i,hi,by omega,he⟩

end A211384Rounding
#print axioms A211384Rounding.shift_one
#print axioms A211384Rounding.shift_both
#print axioms A211384Rounding.Prior.shift_pair
