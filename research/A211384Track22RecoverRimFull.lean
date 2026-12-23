import A211384Track22RecoverRimLimit

/-!
# Both quotients are constant through the last multiples before the failure
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def Snug (z x y : ℕ) : Prop := allowanceAt z x y ≤ a (2*z)*a z

theorem below_one (hh : u ≤ Q p t) (hm : p*t ≤ n)
    (hb : a n < u*a b+a b) (hl : b ≤ t) : Q p t = u := by
  apply le_antisymm _ hh
  by_contra! he
  have hd := Nat.mul_le_mul (show u+1 ≤ Q p t by omega) (term_mono hl)
  rw [Nat.add_mul,Nat.one_mul,quot] at hd
  exact hb.not_ge (hd.trans (term_mono hm))

theorem FirstTilt.all_two (h : FirstTilt n z x y) (hs : Snug z x y)
    (ht : 3*z ≤ t) (hn : 2*t < n) : Q 2 t = Q 2 z := by
  have he := (h.limit_both hs).1
  have hm := term_mono (show 2*z ≤ 3*z by omega)
  exact below_one (h.binary_pre h.base ht hn) hn.le
    (show a n < Q 2 z*a (3*z)+a (3*z) by omega) ht

theorem FirstTilt.all_three (h : FirstTilt n z x y) (hs : Snug z x y)
    (ht : 2*z ≤ t) (hn : 3*t < n) : Q 3 t = Q 3 z :=
  below_one (h.ternary_pre h.base ht hn) hn.le (h.limit_both hs).2 ht

theorem FirstTilt.all_six (h : FirstTilt n z x y) (hs : Snug z x y)
    (ht : z ≤ t) (hn : 6*t < n) :
    a (6*t) = Q 2 z*a (3*t) ∧ a (6*t) = Q 3 z*a (2*t) := by
  constructor
  · rw [←h.all_two hs (by omega : 3*z ≤ 3*t) (by omega),quot,←Nat.mul_assoc]
  rw [←h.all_three hs (by omega : 2*z ≤ 2*t) (by omega),quot,←Nat.mul_assoc]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.below_one
#print axioms A211384Rounding.LastFall.FirstTilt.all_two
#print axioms A211384Rounding.LastFall.FirstTilt.all_three
#print axioms A211384Rounding.LastFall.FirstTilt.all_six
