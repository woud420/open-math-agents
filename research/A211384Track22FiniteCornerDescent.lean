import A211384Track22FiniteCornerWindow

/-!
# Descent outside the four earlier windows and five odd primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def CornerWindow (z : Nat) :=
  ∃ t y d, FourCorner 3 5 7 t ∧ 6≤y ∧ z=210*(t*y) ∧ FourOddSupport 3 5 7 t z ∧
    231*y<d ∧ d≤420*y ∧ SmallFour d ∧
    a (231*y)*a (165*y)*a (105*y)<8*d*modulus d

theorem Peak.corner_window (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) : FiveOdd z ∨ CornerWindow z := by
  rcases h.binary_five hz hs hf hh with ho|⟨t,y,hc,hy,he,hw⟩
  · exact .inl ho
  right
  obtain ⟨hm,ht,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hu := (h.binary_odd_high hz hs hf hh).2
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (by omega : 0<2*q)
  have hl := hc.2.2.2
  have hv := Nat.mul_le_mul_right y (by omega : 11≤t)
  rw [he] at hw ht hm hu
  have ha := h.before.corner_cost (by omega : 0<t*y) (by omega) hw (by omega) hy rfl hm ht hu
  have hb := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (a (105*y)) (Nat.mul_le_mul
    (term_mono (by omega : 231*y≤21*(t*y))) (term_mono (by omega : 165*y≤15*(t*y))))) ha
  obtain ⟨d,h₁,h₂,h₃,h₄⟩ := h.before.corner_window hy (by omega) hb
  exact ⟨t,y,d,hc,corner_size hy hb,he,by rwa [he],h₁,h₂,h₃,h₄⟩

theorem Peak.corner_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬FiveOdd z) (hw : ¬CornerWindow z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent hz hc fun hf=>hw ((h.corner_window hz hs hf hh).resolve_left ho)

end A211384Rounding
#print axioms A211384Rounding.Peak.corner_window
#print axioms A211384Rounding.Peak.corner_descent
