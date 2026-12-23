import A211384Track22RecoverFirstSweep

/-!
# The same lower bound from any earlier integer comparison
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.sweep_any (h : FirstTie n z x y)
    (hb : 2 < b) (hp : 2 ≤ p) (hq : 3 ≤ q) (hn : p*q*b < n) (he : ¬Earlier n) :
    scan n (p*q*b) (paidStart p q b) (n-p*q*b)*a z ≤ a x*a y := by
  have ht := Nat.le_mul_of_pos_left b (Nat.mul_pos (by omega : 0 < p) (by omega : 0 < q))
  have hv := scan_le he (by omega : 2 ≤ p*q*b)
    (show paidStart p q b ≤ a (p*q*b) from h.strict_product hb hp hq hn) (n-p*q*b)
  rw [Nat.add_sub_of_le hn.le] at hv
  exact (Nat.mul_le_mul_right _ hv).trans h.contact

def needsMore (n z x y : ℕ) : Prop :=
  ∃ p q b, 2 < b ∧ 2 ≤ p ∧ 3 ≤ q ∧ p*q*b < n ∧
    a x*a y < scan n (p*q*b) (paidStart p q b) (n-p*q*b)*a z

theorem FirstTie.force_any (h : FirstTie n z x y) (hs : needsMore n z x y) :
    Earlier n := by
  obtain ⟨_,_,_,hb,hp,hq,hn,ht⟩ := hs
  by_contra he
  exact ht.not_ge (h.sweep_any hb hp hq hn he)

theorem tie_descent (hd : ¬ Prior n)
    (hs : ∀ i z x y, i < n → FirstTie i z x y → needsMore i z x y) : Earlier n := by
  obtain ⟨i,z,x,y,hi,h⟩ := earliest_tie hd
  obtain ⟨t,ht,hh⟩ := h.force_any (hs _ _ _ _ hi h)
  exact ⟨t,ht.trans hi,hh⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.sweep_any
#print axioms A211384Rounding.LastFall.FirstTie.force_any
#print axioms A211384Rounding.LastFall.tie_descent
