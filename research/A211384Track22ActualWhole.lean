import A211384Track22ActualAdvance

/-!
# The prime comparison and its bounded replacement
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem tilt_of_loss (hp : 2 ≤ p) (hq : 3 ≤ q) (hz : 1 < z)
    (he : Q p (q*z) < Q p z) : Tilt (p*q*z) z (p*z) (q*z) := by
  refine ⟨hz,Nat.mul_le_mul_right _ hp,Nat.mul_le_mul_right _ hq,?_,?_⟩
  · rw [Nat.mul_mul_mul_comm p z q z,←Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
    omega
  have ht := (value_top (by omega) (by omega)).mp he
  have hh := Nat.mul_lt_mul_of_pos_right ht (positive (by omega : 0 < z))
  rw [value,Nat.mul_right_comm (Q _ _),quot] at hh
  exact hh

theorem FirstTilt.bounds (h : FirstTilt n z x y) :
    6*z ≤ n ∧ n < 36*z ∧ 3*x ≤ n ∧ 2*y ≤ n := by
  obtain ⟨hh,hl,hr⟩ := h.floor
  obtain ⟨hx,hy⟩ := h.small
  have hz := h.base
  refine ⟨hh,?_,hl,hr⟩
  have ht := h.tight.trans_lt ((Nat.mul_le_mul_right y hx.le).trans_lt
    (Nat.mul_lt_mul_of_pos_left hy (show 0 < 4*z by omega)))
  rw [Nat.mul_mul_mul_comm,←Nat.mul_assoc] at ht
  exact Nat.lt_of_mul_lt_mul_right ht

theorem bounded_failure (hd : ¬ Prior n) :
    ∃ i j u v, i < n ∧ FirstTilt i j u v ∧
      2*j ≤ u ∧ u < 4*j ∧ 3*j ≤ v ∧ v < 9*j ∧ 6*j ≤ i ∧ i < 36*j ∧ i = u*v/j := by
  obtain ⟨p,q,z,h,hi⟩ := peak_exists hd
  have ha := h.pair.left.large
  have hb := h.pair.right.large
  have hh : ∃ x y, Tilt (p*q*z) z x y := by
    rcases h.pair.odd with he|he
    · rw [Nat.mul_comm p q]
      exact ⟨_,_,tilt_of_loss hb (by omega) h.base h.symm.loss⟩
    exact ⟨_,_,tilt_of_loss ha (by omega) h.base h.loss⟩
  obtain ⟨x,y,k⟩ := hh
  obtain ⟨i,j,u,v,hl,g⟩ := k.takeFirst
  have hj := g.base
  refine ⟨i,j,u,v,hl.trans_lt hi,g,g.left,g.small.1,g.right,g.small.2,
    g.bounds.1,g.bounds.2.1,?_⟩
  exact Nat.le_antisymm ((Nat.le_div_iff_mul_le (by omega)).mpr g.tight)
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr g.fit))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.tilt_of_loss
#print axioms A211384Rounding.LastFall.FirstTilt.bounds
#print axioms A211384Rounding.LastFall.bounded_failure
