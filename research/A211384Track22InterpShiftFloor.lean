import A211384Track22InterpShiftFinal

/-!
# Specializations using uniform doubling bounds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.shift_floor (h : Prior n) (hi : 1<i) (hn : i<n)
    (hl : Lower n 2 t (4*b+1)) (ht : t≤i/2) (hm : multiplier i≤b) :
    ShiftTriple i := by
  have := hl (i/2) ht (by omega)
  exact h.shift_triple hi hn (by omega)

theorem Prior.shift_low_witness (h : Prior n) (hr : IsPrime r)
    (hn : 2*(r*r)<n) (hh : 2*a (2*(r*r)-1)<a (2*(r*r)))
    (hf : Lower n 2 t 29) (ht : 2*t≤r+1) :
    ∃ i, (r<i ∧ i≤r+2 ∨ r*r-4<i ∧ i<r*r) ∧ ShiftMixed i 7 := by
  have hl := h.shift_large hr hn hh
  have hv := Nat.mul_le_mul_right r hl
  obtain ⟨i,hi,hj,_,hm⟩ := h.shift_seven hr hl hn hh
  exact ⟨i,hi,h.shift_floor (by omega) (by omega) hf (by omega) hm,hm,hj⟩

theorem Prior.shift_pair_floor (h : Prior n) (hr : IsPrime r)
    (hn : 2*(r*r)<n) (hh : 2*a (2*(r*r)-1)<a (2*(r*r)))
    (hf : Lower n 2 t 129) (ht : 2*t≤r+1) :
    (∃ i, r*r-4<i ∧ i<r*r ∧ ShiftMixed i 32) ∨
    (∃ i, r<i ∧ i≤r+2 ∧ ShiftMixed i 3) ∧
    (∃ i, 2*r-4<i ∧ i<2*r ∧ ShiftMixed i 10) := by
  have hl := h.shift_large hr hn hh
  have hv := Nat.mul_le_mul_right r hl
  have he (i b : Nat) (hi : r<i) (hu : i<2*(r*r)) (hb : b≤32)
      (hj : (b+1)*a (i-1)<b*a i) (hm : multiplier i≤b) : ShiftMixed i b := by
    exact ⟨h.shift_floor (by omega) (by omega) hf (by omega)
      (by omega : multiplier i≤32),hm,hj⟩
  rcases h.shift_pair hr hl hn hh with ⟨i,hi,hu,hj,_,hm⟩|⟨⟨i,hi,hu,hj,_,hm⟩,⟨k,hk,hv',hw,_,hx⟩⟩
  · exact .inl ⟨i,hi,hu,he i 32 (by omega) (by omega) (by decide) hj hm⟩
  exact .inr ⟨⟨i,hi,hu,he i 3 hi (by omega) (by decide) hj hm⟩,
    k,hk,hv',he k 10 (by omega) (by omega) (by decide) hw hx⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.shift_floor
#print axioms A211384Rounding.Prior.shift_low_witness
#print axioms A211384Rounding.Prior.shift_pair_floor
