import A211384Track22ActualNeighborTest

/-!
# Recovering all terms in a short interval from one fixed divisor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem recover_short_row (hp : 0 < p) (hb : 0 < b) (hx : b ≤ x) (hy : x ≤ y)
    (hw : Q p y*(a y-a b) < a b) :
    a (p*x)/a b = Q p x ∧ a (p*x)%a b = Q p x*(a x-a b) ∧
    a (p*x)%a b / (a (p*x)/a b) = a x-a b := by
  have hl := narrow_order hy (le_refl (Q p y))
    ((Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (term_mono hx) _)).trans_lt
      (hw.trans_le (term_mono hx)))
  have hh := (Nat.mul_le_mul hl (Nat.sub_le_sub_right (term_mono hy) (a b))).trans_lt hw
  have ht := Nat.mul_le_mul_left (Q p x) (term_mono hx)
  rw [Nat.mul_sub,quot] at hh
  rw [quot] at ht
  have he : a (p*x)/a b = Q p x := by
    apply Nat.div_eq_of_lt_le
    · exact ht
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have ha : a (p*x)%a b = Q p x*(a x-a b) := by
    have hm := Nat.mod_add_div (a (p*x)) (a b)
    rw [he,Nat.mul_comm (a b)] at hm
    rw [Nat.mul_sub,quot]
    omega
  exact ⟨he,ha,by rw [ha,he,Nat.mul_div_cancel_left _ (q_pos hp (by omega : 0 < x))]⟩

def rowOffset (p b x : ℕ) := a (p*x)%a b / (a (p*x)/a b)

theorem short_row_descent (hp : 0 < p) (hb : 0 < b) (hx : b < x) (hy : x ≤ y)
    (hw : Q p y*(a y-a b) < a b) (hi : 26 ≤ x) (hn : x < n) (hc : ¬x.Prime)
    (hr : rowOffset p b x ≤ rowOffset p b (x-1)+1) :
    Earlier n := by
  unfold rowOffset at hr
  rw [(recover_short_row hp hb hx.le hy hw).2.2,
    (recover_short_row hp hb (by omega : b ≤ x-1) (by omega : x-1 ≤ y) hw).2.2] at hr
  have hh := term_mono (show b ≤ x-1 by omega)
  have hv := gap (show x-1 ≤ x by omega)
  exact ⟨x,hn,by omega,hc,by omega,by omega,by rw [←a_eq,←a_eq];omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.recover_short_row
#print axioms A211384Rounding.LastFall.short_row_descent
