import A211384Track22JointFixedTwentyMiddle

/-!
# A triple of deletion charges at twenty-three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fixed_23 (h : Prior n) (hx : 10000≤x) (hy : 46*x+100≤y)
    (hz : 6*y+100≤z) (hu : 2*z+100≤23*y) (ht : 46*z+100≤t) (hn : 46*t<n)
    (hc : Q 2 x≤b) (hc' : Q 2 (23*x)≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b)
    (hh : Q 2 (23*y)≤b) (hi : Q 2 (23*z)≤b) (hj : Q 2 t≤b) (hk : Q 2 (23*t)≤b) :
    Q 23 x^2*Q 23 y*Q 23 z≤b^24*Q 23 t := by
  have ha := h.fixed_first_wide hx (by decide : 17≤23) (by decide) (by omega) (by omega : 6*y≤z)
    (by omega) (by omega) hc hc' hf hg
  have hb := h.fixed_pair_23 (by omega) hz hu ht (by omega) hh hi hj
  have hc'' := Nat.pow_le_pow_left ha 2
  rw [Nat.mul_pow,←Nat.pow_mul] at hc''
  have hd := Nat.le_trans hc'' (Nat.mul_le_mul_left _ hb)
  rw [←Nat.mul_assoc,←Nat.pow_add] at hd
  have he := h.fixed_middle_23 (by omega) hz hu ht (by omega) hf hg hh hi hj
  have hj' := h.fixed_last (by omega) (by decide : 17≤23) (by decide)
    (by omega : 2*(23*z)+100≤t) (by omega) hg hi hj
  have hm := Nat.mul_le_mul hj' (Nat.mul_le_mul he hd)
  rw [Nat.mul_mul_mul_comm (b^6),Nat.mul_mul_mul_comm,←Nat.pow_add,←Nat.pow_add,
    ←Nat.pow_two (Q 3 _)] at hm
  rw [Nat.pow_succ b 23,Nat.mul_assoc (b^23),Nat.mul_comm _ (Q 23 z),Nat.mul_comm _ (Q 23 y)]
  apply Nat.le_trans hm
  apply Nat.mul_le_mul_left
  have ht' := h.off_five_pack_five (by decide : 21*4^0≤23) (by omega : 10000≤t)
    (by omega : 2*(23*t)<n)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
  rw [Nat.mul_assoc b,quot]
  have hk' := Nat.mul_le_mul_right (a (23*t)) hk
  rw [quot] at hk'
  exact Nat.le_trans ht' hk'

end A211384Rounding
#print axioms A211384Rounding.Prior.fixed_23
