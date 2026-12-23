import A211384Track22RecoverDeep
import A211384Track22FiniteSquareDilationHeight

/-!
# Comparing the doubling ratios at the two deletions
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

/-- A record of a(2w)/a(w)² on the nontrivial indices. -/
def HighRatio (w : ℕ) : Prop :=
  ∀ j, 1 < j → j ≤ w → Q 2 j * a w ≤ Q 2 w * a j

theorem HighRatio.square (h : HighRatio w) (hi : 1 < i) (hw : i ≤ w) :
    Q 2 i ^ 2 * a w ≤ Q 2 w * a (2*i) := by
  rw [Nat.pow_two,Nat.mul_assoc]
  refine (Nat.mul_le_mul_left _ (h i hi hw)).trans ?_
  rw [Nat.mul_left_comm,quot]

theorem HighRatio.two (h : HighRatio w) (hw : 1 < w) (hi : 1 < i)
    (hj : 1 < j) (ht : 2*j ≤ w) (hu : 2*i ≤ w)
    (hb : b^2 * a (2*i) ≤ a w) :
    b * (Q 2 i * Q 2 j) ≤ Q 2 w := by
  have hx := h.square hi (by omega)
  have hy := h.square hj (by omega)
  have hh := Nat.mul_le_mul_left (b^2) (Nat.mul_le_mul hx hy)
  rw [Nat.mul_mul_mul_comm (Q 2 i ^ 2),←Nat.mul_pow,←Nat.mul_assoc (b^2),
    ←Nat.mul_pow,Nat.mul_mul_mul_comm (Q 2 w),Nat.mul_left_comm (b^2),
    ←Nat.mul_assoc (b^2)] at hh
  have hs := Nat.mul_le_mul hb (term_mono ht)
  have hl := hh.trans (Nat.mul_le_mul_left _ hs)
  have hm := positive (by omega : 0 < w)
  have he := Nat.le_of_mul_le_mul_right hl (Nat.mul_pos hm hm)
  rw [←Nat.pow_two] at he
  apply Nat.le_of_not_lt
  intro hx
  exact he.not_gt (Nat.pow_lt_pow_left hx (by decide))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.HighRatio.square
#print axioms A211384Rounding.LastFall.HighRatio.two
