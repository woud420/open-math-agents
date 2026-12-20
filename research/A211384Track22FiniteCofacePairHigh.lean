import A211384Track22FiniteCofacePairCharges
import A211384Track22OriginScalePeak
import A211384Track22FiniteInterp

/-!
# An earlier unit step from a bound on the two deleted rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.pair_budget_high (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hr : IsPrime r) (ht : IsPrime s) (ho : ¬2∣r)
    (hl : 3≤r) (hu : r≤s) (hx : s≤x) (he : z=r*(s*x)) :
    a (z-1)*(G r s x*a x)<pairBudget r s x*a (faceShift r x) := by
  have hv := h.modulus_square_high hz hs hf hh
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  subst z
  exact Nat.lt_of_lt_of_le (h.before.face_surge hl hu hx ho hn hv)
    (Nat.mul_le_mul_right _ (pair_budget_le hr ht (by omega)))

theorem Peak.pair_interval_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hr : IsPrime r) (ht : IsPrime s) (ho : ¬2∣r)
    (hl : 3≤r) (hu : r≤s) (hx : s≤x) (he : z=r*(s*x))
    (hm : ∀ d, x<d → d≤faceShift r x → modulus d≤b)
    (hb : pairBudget r s x*(a x+(faceShift r x-x)*b)≤a (z-1)*(G r s x*a x)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  exact Nat.not_le_of_lt (h.pair_budget_high hz hs hf hh hr ht ho hl hu hx he)
    (Nat.le_trans (Nat.mul_le_mul_left _ (face_window_fee (by omega) (Nat.le_add_right ..) hm)) hb)

end A211384Rounding
#print axioms A211384Rounding.Peak.pair_budget_high
#print axioms A211384Rounding.Peak.pair_interval_descent
