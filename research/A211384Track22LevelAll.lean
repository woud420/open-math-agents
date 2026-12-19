import A211384Track22LevelExcess

/-!
# The row at the larger base needs no parity exception
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem quotient_spacing (hz : 0<z) (hi : 0<i) (hl : i≤j) :
    Q i z+(j-i)≤Q j z := by
  have ht := block_gain hz hi hl
  rw [Nat.mul_comm z i,Nat.mul_comm z j] at ht
  apply Nat.le_of_mul_le_mul_right _ (positive hz)
  rwa [Nat.add_mul,quot,quot]

theorem Peak.row_all (h : Peak p q z) (hb : 0<b)
    (hd : lossDiv p q z∣b) (hi : 0<i) (hl : i<q) :
    b*(Q i (p*z)+(q-i))≤(b-1)*Q q z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hz := h.base
  have hl' : lossDiv q p z∣b := by
    rw [need_greedy (by omega) (by omega) (by omega),need_symm,Nat.mul_comm q p,
      ←need_greedy (by omega) (by omega) (by omega)]
    exact hd
  have hh := level_gap (by have := h.symm.loss;omega) h.symm.loss hl' hb
  rw [Nat.mul_comm b,Nat.mul_comm (b-1)]
  exact Nat.le_trans (Nat.mul_le_mul_right b (quotient_spacing
    (Nat.mul_pos (by omega) (by omega)) hi (Nat.le_of_lt hl))) hh

theorem Peak.row_before (h : Peak p q z) (hi : 0<i) (hl : i<q) :
    requirement p q z*(Q i (p*z)+(q-i))≤(requirement p q z-1)*Q q z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hz := h.base
  have := need_bigger (by omega) (by omega) (by omega) h.loss
  refine h.row_all (by omega) ?_ hi hl
  rw [need_greedy (by omega) (by omega) (by omega)]
  exact residual_dvd ..

end A211384Rounding
#print axioms A211384Rounding.quotient_spacing
#print axioms A211384Rounding.Peak.row_all
#print axioms A211384Rounding.Peak.row_before
