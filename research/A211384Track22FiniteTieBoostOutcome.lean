import A211384Track22FiniteTieBoostGreedy

/-!
# A descent test at the first changed proper divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tie_first_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hq : z^7≤q)
    (hh : ∀ i, TieColumn q z i →
      Nat.Coprime (multiplier i) (a (q-1)) ∧ interior i q<Q i (q-1)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  obtain ⟨i,hi⟩ := h.tie_origin hz (by omega) hs hf hq
  obtain ⟨hm,ht⟩ := hh i hi
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<7)) hq
  by_cases hd : a i∣Q i (q-1)
  · exact Nat.not_le_of_lt ht (hi.previous h.pair.right (by omega) hd)
  obtain ⟨h₁,h₂⟩ := hi.missing h.pair.right (by omega) hd
  rw [hm.gcd_eq_one] at h₂
  have := Nat.eq_one_of_dvd_one h₂
  omega

theorem Peak.tie_charge_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z)
    (ht : TieRange q z u t) (hv : Q 2 q≤Q 2 z*t) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  exact fun hf=>Nat.not_le_of_lt (h.tie_variation hz (by omega) hs hf he ht) hv

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_first_descent
#print axioms A211384Rounding.Peak.tie_charge_descent
