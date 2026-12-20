import A211384Track22FiniteLaneEighth

/-!
# A large binary slot count requires four distinct odd primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.binary_odd_high (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) :
    SpanOdd z ∧ a (z-1)^3<8*a (2*z) := by
  have hq := h.pair.right.large
  have ht := h.high_slot hz hs hf hh
  have hv := slot_gcd h
  have hb := cube_break (positive (by omega : 0<z-1)) (by omega : a (z-1)<2*Q 2 z)
    (h.origin_high hz hs hf hh).1
  rw [quot] at hb
  refine ⟨?_,hb⟩
  rcases ht.2.2 with ho|⟨x,j,rfl,hx,hc,_⟩
  · exact ho
  obtain ⟨hm,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hn := Nat.le_mul_of_pos_left (210*x) (by omega : 0<2*q)
  have hu := h.before.lane_eighth (by omega) hc hn hm ha
  have hl := above (by omega : 1<21*x)
  have h₁ := Nat.le_trans (by omega : 8≤a (21*x))
    (Nat.le_mul_of_pos_right _ (positive (by omega : 0<15*x)))
  rw [Nat.mul_assoc] at hu
  rw [Nat.mul_comm 8] at hb
  exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ h₁) hu) hb)

theorem Peak.high_slot_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬SpanOdd z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent hz hc fun hf=>ho (h.binary_odd_high hz hs hf hh).1

end A211384Rounding
#print axioms A211384Rounding.Peak.binary_odd_high
#print axioms A211384Rounding.Peak.high_slot_descent
