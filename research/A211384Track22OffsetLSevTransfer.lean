import A211384Track22OffsetLSevPair

/-!
# Joint estimate across a single exceptional separation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.off_sev_transfer (h : Prior n) (hx : 10000≤x) (hy : 34*x≤y)
    (hz : 6*y+100≤z) (hu : 2*z+100≤17*y) (ht : 34*z+100≤t) (hn : 34*t<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b)
    (hh : Q 2 (17*y)≤b) (hi : Q 2 (17*z)≤b) (hj : Q 2 t≤b) (hk : Q 2 (17*t)≤b) :
    Q 17 x^2*Q 17 y*Q 17 z≤b^20*Q 17 t := by
  have ha := h.off_sev_first hx hy (by omega : 6*y≤z) hu (by omega) hc hf hg
  have hb := h.off_sev_pair (by omega) hz hu ht hn hh hi hj
  have hc' := Nat.mul_le_mul ha ha
  rw [Nat.mul_mul_mul_comm,←Nat.pow_two,←Nat.pow_add,←Nat.pow_two] at hc'
  have hd := Nat.le_trans hc' (Nat.mul_le_mul_left _ hb)
  rw [←Nat.mul_assoc,←Nat.pow_add] at hd
  have he := h.off_sev_middle (by omega) hz hu (by omega : 34*z≤t) (by omega) hf hg hh hi hj
  have hj' := h.off_sev_last (by omega) (by omega : 34*z≤t) (by omega) hg hj
  have hl := h.off_seventeen_pack (by omega) hn hk
  have hm := Nat.mul_le_mul hj' (Nat.mul_le_mul he hd)
  rw [Nat.mul_mul_mul_comm (b^5),Nat.mul_mul_mul_comm (b^3),←Nat.pow_add,←Nat.pow_add] at hm
  rw [Nat.pow_succ b 19,Nat.mul_assoc (b^19),Nat.mul_comm _ (Q 17 z),Nat.mul_comm _ (Q 17 y)]
  exact Nat.le_trans hm (Nat.mul_le_mul_left _ hl)

end A211384Rounding
#print axioms A211384Rounding.Prior.off_sev_transfer
