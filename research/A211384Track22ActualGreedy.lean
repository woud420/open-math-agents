import A211384Track22ActualSpike
import A211384Track22ActualRow

/-!
# Explicit product factors on the powers of two, three, five, and seven
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def Checked (b i c : ℕ) :=
  1 < b ∧ 1 ≤ i ∧ c * a (b^(i+1)) < R b i^(i-1)

theorem from_data (hb : 1 < b) (hi : 1 ≤ i) (hx : b^(i+1) ≤ 4096)
    (ht : c * valuesAt (b^(i+1)) <
      (valuesAt (b^(i+1))/valuesAt (b^i))^(i-1)) : Checked b i c := by
  have hl := Nat.pow_le_pow_right (show 0 < b by omega) (show i ≤ i+1 by omega)
  rw [table_sound _ (Nat.pow_pos (by omega)) hx,
    table_sound _ (Nat.pow_pos (by omega)) (hl.trans hx)] at ht
  exact ⟨hb,hi,by rw [R,Q,←Nat.pow_succ']; exact ht⟩

theorem check_three₅ : Checked 3 5 321726 := by
  apply from_data <;> decide +kernel

theorem check_three₆ : Checked 3 6 196307048788 := by
  apply from_data <;> decide +kernel

theorem check_two : Checked 2 11 100702177629666409238885694962316 := by
  apply from_data <;> decide +kernel

theorem check_five : Checked 5 4 10182802539 := by
  apply from_data <;> decide +kernel

theorem check_seven : Checked 7 3 37 := by
  apply from_data <;> decide +kernel

def Lost (b i n : ℕ) :=
  ∃ j, i ≤ j ∧ b^(j+2) ≤ n ∧ Q b (b*(b^j)) < Q b (b^j)

theorem Checked.loss (h : Checked b i c) (hx : b^i ≤ x) (hy : b^i ≤ y)
    (hs : a (x*y) ≤ c*a x*a y) : Lost b i (x*y) := by
  obtain ⟨j,hj,_,hl,hh⟩ := product_fall h.1 h.2.1 hx hy h.2.2 hs
  exact ⟨j,hj,hl,hh⟩

theorem Checked.square (h : Checked b i c) (hx : b^i ≤ x)
    (hs : a (x^2) ≤ c*a x^2) : Lost b i (x^2) := by
  obtain ⟨j,hj,_,hl,hh⟩ := fall h.1 h.2.1 hx h.2.2 hs
  exact ⟨j,hj,hl,hh⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.check_three₅
#print axioms A211384Rounding.LastFall.check_three₆
#print axioms A211384Rounding.LastFall.check_two
#print axioms A211384Rounding.LastFall.check_five
#print axioms A211384Rounding.LastFall.check_seven
#print axioms A211384Rounding.LastFall.Checked.loss
#print axioms A211384Rounding.LastFall.Checked.square
