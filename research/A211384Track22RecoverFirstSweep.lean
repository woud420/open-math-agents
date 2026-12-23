import A211384Track22RecoverFirstPrefix

/-!
# Counting every strict step in the two upper quotient rows
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.strict_product (h : FirstTie n z x y)
    (hz : 2 < b) (hp : 2 ≤ p) (hq : 3 ≤ q) (hn : p*q*b < n) :
    Q p b*Q q b*a b+L p q b ≤ a (p*q*b) := by
  have hd := h.lower hp hz (Nat.mul_le_mul_right _ hq) (by rwa [←Nat.mul_assoc])
  have hu := Nat.mul_le_mul_right (a (q*b)) hd
  rw [quot p (q*b),←Nat.mul_assoc p q,Nat.add_mul,Nat.one_mul] at hu
  have hh := positive (Nat.mul_pos (by omega : 0 < q) (by omega : 0 < b))
  have he : Q p b*a (q*b) < a (p*q*b) := by omega
  rw [←quot q b,←Nat.mul_assoc,←pair_eq,←top_value hp (by omega) hz] at he
  have hm := Nat.mul_le_mul_right (L p q b)
    (show G p q b+1 ≤ H p q b from Nat.lt_of_mul_lt_mul_right he)
  rw [Nat.add_mul,Nat.one_mul,pair_eq,top_value hp (by omega) hz] at hm
  exact hm

def paidStart (p q z : ℕ) := Q p z*Q q z*a z+L p q z

theorem FirstTie.sweep (h : FirstTie n z x y)
    (hp : 2 ≤ p) (hq : 3 ≤ q) (hn : p*q*z < n) (he : ¬Earlier n) :
    scan n (p*q*z) (paidStart p q z) (n-p*q*z)*a z ≤ a x*a y := by
  have hz := h.after_two
  have ht := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0 < p) (by omega : 0 < q))
  have hv := scan_le he (by omega : 2 ≤ p*q*z)
    (show paidStart p q z ≤ a (p*q*z) from h.strict_product hz hp hq hn) (n-p*q*z)
  rw [Nat.add_sub_of_le hn.le] at hv
  exact (Nat.mul_le_mul_right _ hv).trans h.contact

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.strict_product
#print axioms A211384Rounding.LastFall.FirstTie.sweep
