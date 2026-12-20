import A211384Track22FiniteCornerFive

/-!
# Descent unless the earlier interval contains a modulus with five prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def CornerFive (z : Nat) :=
  ∃ t y d, FourCorner 3 5 7 t ∧ 6≤y ∧ z=210*(t*y) ∧ FourOddSupport 3 5 7 t z ∧
    231*y<d ∧ d≤420*y ∧ FifthFactor d ∧
    a (231*y)*a (165*y)*a (105*y)<8*d*modulus d

theorem Peak.corner_link (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) : FiveOdd z ∨ CornerFive z := by
  rcases h.corner_window hz hs hf hh with ho|⟨t,y,d,hc,hy,he,hw,hd,hv,_,hu⟩
  · exact .inl ho
  have hl := hc.2.2.2
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (by omega : 0<2*q)
  have hi := Nat.mul_le_mul_right y (by omega : 11≤t)
  exact .inr ⟨t,y,d,hc,hy,he,hw,hd,hv,h.before.corner_five hy (by omega) hd hv hu,hu⟩

theorem Peak.corner_five_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬FiveOdd z) (hw : ¬CornerFive z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent hz hc fun hf=>hw ((h.corner_link hz hs hf hh).resolve_left ho)

end A211384Rounding
#print axioms A211384Rounding.Peak.corner_link
#print axioms A211384Rounding.Peak.corner_five_descent
