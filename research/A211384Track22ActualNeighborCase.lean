import A211384Track22ActualNeighborRange

/-!
# Minimum accumulated growth of the remainders in a short interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem short_row_difference (hp : 0 < p) (hb : 0 < b) (hx : b ≤ x) (hy : x+1 ≤ y)
    (hw : Q p y*(a y-a b) < a b) (he : ¬ Earlier n) :
    a (p*x)%a b + (a (p*(x+1))/a b)*fee n (x+1) +
      (a (p*(x+1))/a b-a (p*x)/a b)*rowOffset p b x ≤ a (p*(x+1))%a b := by
  obtain ⟨h₁,h₂,h₃⟩ := recover_short_row hp hb hx (by omega : x ≤ y) hw
  obtain ⟨h₄,h₅,_⟩ := recover_short_row hp hb (by omega) hy hw
  have hl := narrow_order hy (le_refl (Q p y))
    ((Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (term_mono (by omega : b ≤ x+1)) _)).trans_lt
      (hw.trans_le (term_mono (by omega : b ≤ x+1))))
  have ht := narrow_order (by omega : x ≤ x+1) hl
    ((Nat.mul_le_mul_left _ (show a (x+1)-a x ≤ a y-a b by
      have := term_mono hy;have := term_mono hx;omega)).trans_lt (hw.trans_le (term_mono hx)))
  have hv := fee_bound he x
  have hh := term_mono hx
  have hr := Nat.mul_le_mul_left (Q p (x+1))
    (show a x-a b + fee n (x+1) ≤ a (x+1)-a b by omega)
  have hk := Nat.mul_le_mul_right (a x-a b) ht
  rw [Nat.mul_add] at hr
  unfold rowOffset
  rw [h₃,h₂,h₁,h₄,h₅,Nat.sub_mul]
  omega

def rowMinimum (n p b i : ℕ) :=
  (a (p*i)/a b)*fee n i + (a (p*i)/a b-a (p*(i-1))/a b)*rowOffset p b (i-1)

theorem short_row_budget (hp : 0 < p) (hb : 0 < b)
    (hw : Q p (b+w)*(a (b+w)-a b) < a b) (he : ¬Earlier n) :
    accumulated (rowMinimum n p b) b w ≤ a (p*(b+w))%a b := by
  suffices ∀ j, j ≤ w → accumulated (rowMinimum n p b) b j ≤ a (p*(b+j))%a b from
    this w le_rfl
  intro j
  induction j with
  | zero => simp [accumulated]
  | succ j ih =>
    intro hj
    have hv := short_row_difference hp hb (by omega : b ≤ b+j)
      (by omega : b+j+1 ≤ b+w) hw he
    have ht := ih (by omega)
    unfold accumulated at *
    rw [sum_range_succ,rowMinimum,Nat.add_sub_cancel,show b+j.succ=b+j+1 by omega]
    omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.short_row_difference
#print axioms A211384Rounding.LastFall.short_row_budget
