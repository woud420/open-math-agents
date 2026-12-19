import A211384Track22FiniteInterpPrice
import A211384Track22HalvingJump
import A211384Track22InterpShiftFloor

/-!
# Earlier counterexamples and uniform restrictions on the small multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.earlier_binary_price (h : Peak 2 q z) (hw : Widest 2 q z)
    (hz : 26≤z) (hc : ¬Nat.Prime z) (ht : ¬ThreeDistinct z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : ¬(JumpAlternative 2 q z ∧ TopWindow 2 q z 1 ∧
      a z≤Q 2 (q*z)*a (z-1) ∧ 6*Q 2 z≤a (z-1))) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent hz hc fun hf=>hh (h.binary_two_price hw hz hs hf ht)

theorem Peak.earlier_binary_half (h : Peak 2 q z) (hw : Widest 2 q z)
    (hz : 26≤z) (hc : ¬Nat.Prime z) (ht : ¬ThreeDistinct z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hj : a z≤4*(a (z-1)+2))
    (hh : ¬(Q 2 z=2*Q 2 (q*z) ∧ Q q z=2*Q q (2*z) ∧
      multiplier (2*q*z)=1 ∧ Q q z<Q q (z-1))) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent hz hc fun hf=>hh (h.binary_only_half hw hz hs hf ht hj)

theorem shifts_uniform (b : Nat) :
    ∃ t, ∀ n i, Prior n → t≤ i → i<n → multiplier i≤b → ShiftTriple i := by
  obtain ⟨w,hw⟩ := doubling_bound (4*b)
  refine ⟨2*w+2,?_⟩
  intro n i h hi hn hm
  apply h.shift_triple (by omega) hn
  exact Nat.lt_of_not_ge fun hh=>Nat.not_lt_of_ge (by omega : w≤ i/2)
    (hw n _ h (by omega) (Nat.le_trans hh (by omega)))

theorem shift_prime_pair_uniform :
    ∃ w, ∀ n r, Prior n → IsPrime r → w≤r → 2*(r*r)<n →
      2*a (2*(r*r)-1)<a (2*(r*r)) →
      (∃ i, r*r-4< i ∧ i<r*r ∧ ShiftMixed i 32) ∨
      (∃ i, r< i ∧ i≤r+2 ∧ ShiftMixed i 3) ∧
      (∃ i, 2*r-4< i ∧ i<2*r ∧ ShiftMixed i 10) := by
  obtain ⟨w,hw⟩ := doubling_bound 128
  refine ⟨2*w,?_⟩
  intro n r h hr hl hn hh
  refine h.shift_pair_floor hr hn hh (t:=w) ?_ (by omega)
  intro i hi hu
  exact Nat.lt_of_not_ge fun ht=>Nat.not_lt_of_ge hi (hw n i h hu ht)

end A211384Rounding
#print axioms A211384Rounding.Peak.earlier_binary_price
#print axioms A211384Rounding.Peak.earlier_binary_half
#print axioms A211384Rounding.shifts_uniform
#print axioms A211384Rounding.shift_prime_pair_uniform
