import A211384Track22RecoverOptimalUpper

/-!
# The first step above the base also has to be large
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem BestTie.twin_square (h : BestTie n z x (x+2)) (hp : x.Prime)
    (hq : (x+2).Prime) :
    3*(z+1) ≤ x+1 ∧ a (x+1)^2*a z < a x*a (x+2)*a (z+1) := by
  have hz := h.after_two
  have hb := h.twin_band hp hq
  have hn := (h.twin_product hq).1
  have ht : 3*(z+1) ≤ x+1 := by
    by_contra! he
    have hd := (h.twin_product hq).2
    have hl : x+1=3*z+1 ∨ x+1=3*z+2 := by omega
    rcases hl with hh|hh
    · rw [hh,show (3*z+1)^2=z*(9*z+6)+1 by ring] at hd
      have := (Nat.dvd_add_iff_right (Nat.dvd_mul_right z (9*z+6))).mpr hd
      have := Nat.le_of_dvd (show 0 < 1 by decide) this
      omega
    rw [hh,show (3*z+2)^2=z*(9*z+12)+4 by ring] at hd
    have hl' := (Nat.dvd_add_iff_right (Nat.dvd_mul_right z (9*z+12))).mpr hd
    have := Nat.le_of_dvd (show 0 < 4 by decide) hl'
    have hx : x=10 ∨ x=13 := by omega
    rcases hx with rfl|rfl
    · exact (by decide : ¬ Nat.Prime 10) hp
    exact (by decide : ¬ Nat.Prime (13+2)) hq
  have hh := h.larger (by omega : z < z+1) (by omega : 2*(z+1) ≤ x+1) ht (by
    rw [←sq,hn,Nat.mul_add,Nat.mul_one];omega)
  have hi := Nat.mul_lt_mul_of_pos_right hh (positive (by omega : 0 < z))
  rw [Nat.mul_right_comm (a n)] at hi
  rw [sq]
  exact ⟨ht,hi.trans_le (Nat.mul_le_mul_right _ h.contact)⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.twin_square
