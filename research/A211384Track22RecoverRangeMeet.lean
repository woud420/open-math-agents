import A211384Track22RecoverRangeResidue

/-!
# Joining the forward and backward bounds at a chosen quotient
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.backward (h : FirstTie n z x y)
    (hi : 3 ≤ i) (hl : i ≤ n) (he : ¬ Earlier n) :
    a i + backCost n n (a x*a y/a z) (n-i) ≤ a x*a y/a z := by
  have hz := h.after_two
  have hu := (Nat.le_div_iff_mul_le (positive (by omega : 0 < z))).mpr h.contact
  have hv := rewind_upper he (by omega : 3+(n-i) ≤ n) hu
  have hh := backCost_exact he (by omega : 3+(n-i) ≤ n) hu
  rw [show n-(n-i)=i by omega] at hv
  omega

theorem FirstTie.meeting (h : FirstTie n z x y)
    (hp : 2 ≤ p) (hq : 3 ≤ q) (hb : 2 < b)
    (hi : p*q*b ≤ i) (hl : i ≤ n) (ht : p*q*b < n) (he : ¬ Earlier n) :
    scan n (p*q*b) (paidStart p q b) (i-p*q*b) +
      backCost n n (a x*a y/a z) (n-i) ≤ a x*a y/a z := by
  have hg := Nat.le_mul_of_pos_left b (Nat.mul_pos (by omega : 0 < p) (by omega : 0 < q))
  have ha := scan_le he (by omega : 2 ≤ p*q*b)
    (show paidStart p q b ≤ a (p*q*b) from h.strict_product hb hp hq ht) (i-p*q*b)
  rw [Nat.add_sub_of_le hi] at ha
  exact (Nat.add_le_add_right ha _).trans (h.backward (by omega) hl he)

theorem FirstTie.meeting_force (h : FirstTie n z x y)
    (hp : 2 ≤ p) (hq : 3 ≤ q) (hb : 2 < b)
    (hi : p*q*b ≤ i) (hl : i ≤ n) (ht : p*q*b < n)
    (hc : a x*a y/a z < scan n (p*q*b) (paidStart p q b) (i-p*q*b) +
      backCost n n (a x*a y/a z) (n-i)) : Earlier n := by
  by_contra he
  exact hc.not_ge (h.meeting hp hq hb hi hl ht he)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.backward
#print axioms A211384Rounding.LastFall.FirstTie.meeting
#print axioms A211384Rounding.LastFall.FirstTie.meeting_force
