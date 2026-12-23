import A211384Track22ActualNeighborTotal

/-!
# Recovering a quotient by division of a short upper interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem short_quotient_floor (hb : 0 < b) (hx : b < x) (hy : x < y)
    (hw : Q p y*(a y-a b) < a b) :
    Q p x ≤ Q p y ∧ (a (p*y)-a (p*x))/a b = Q p y-Q p x := by
  have ht := narrow_order hy.le (le_refl (Q p y))
    ((Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (term_mono hx.le) _)).trans_lt
      (hw.trans_le (term_mono hx.le)))
  refine ⟨ht,?_⟩
  have he := positive hb
  have hj := Nat.mul_le_mul ht (Nat.sub_le_sub_right (term_mono hy.le) (a b))
  have hx' := Nat.mul_le_mul_left (Q p x) (term_mono hx.le)
  have hy' := Nat.mul_le_mul_left (Q p y) (term_mono (hx.trans hy).le)
  have ha := Nat.mul_le_mul_right (a b) ht
  rw [Nat.mul_sub,Nat.mul_sub,quot,quot] at hj
  rw [Nat.mul_sub,quot] at hw
  rw [quot] at hx' hy'
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul]
    omega
  rw [Nat.add_mul,Nat.one_mul,Nat.sub_mul]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.short_quotient_floor
