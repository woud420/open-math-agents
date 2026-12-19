import A211384Track22EdgeCases

/-!
# A uniform cap on all passing rounded products
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def Test.cap (r : Test) (b l : Nat) :=
  2*r.xp*(2*r.xq) ≤ l*b ∧ 2*r.xp*r.kq ≤ l ∧
  r.kp*(2*r.xq) ≤ l ∧ r.kp*r.kq*r.value ≤ l

theorem Test.cap_fail {r : Test} (hr : r.fits r.value) (hb : 0<b)
    (hc : r.cap b n) (hl : r.top*n < r.left) :
    ¬r.fits b := by
  intro hf
  have hh := Test.combine hr hf
  have hp := edge_product hb (Nat.le_max_left b r.value) (Nat.le_max_right b r.value)
    (side_cases r.xp r.kp r.gcd _) (side_cases r.xq r.kq r.gcd _)
    hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  exact Nat.not_le_of_lt hl (Nat.le_trans hh (Nat.mul_le_mul_left _ hp))

theorem Crossing.cap_fail (h : Crossing p q z) (hb : 0<b)
    (hc : (test p q z).cap b n) (hl : T p q z*n < (test p q z).left) :
    ¬(test p q z).fits b :=
  Test.cap_fail h.valid hb hc hl

def edgeCap (p q z b : Nat) :=
  2*a (p*z-1)*(2*a (q*z-1)) ≤ a (p*q*z-1)*b ∧
  2*a (p*z-1)*K q z ≤ a (p*q*z-1) ∧
  K p z*(2*a (q*z-1)) ≤ a (p*q*z-1) ∧
  K p z*K q z*largest z ≤ a (p*q*z-1)

theorem Crossing.edge_cap_fail (h : Crossing p q z) (hb : 0<b)
    (hc : edgeCap p q z b) : ¬(edge p q z).fits b := by
  have hh : (edge p q z).cap b (a (p*q*z-1)) :=
    ⟨hc.1,hc.2.1,hc.2.2.1,Nat.le_trans (Nat.mul_le_mul_left _ (step_le h.hz)) hc.2.2.2⟩
  apply Test.cap_fail h.edge_valid hb hh
  have ht : T p q z ≤ G p q z := Nat.le_trans (Nat.div_mul_le_self ..) (Nat.sub_le ..)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ht)
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) h.gpos)

end A211384Rounding
#print axioms A211384Rounding.Test.cap_fail
#print axioms A211384Rounding.Crossing.cap_fail
#print axioms A211384Rounding.Crossing.edge_cap_fail
