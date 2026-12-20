import A211384Track22FiniteReturnTieDivisor
import A211384Track22FiniteInterp

/-!
# A divisibility obstruction to a successful proposal
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- The gcd of the two lower quotients has to fit into one short integer interval.
The same interval must contain the additional residual from the two base values. -/
theorem Peak.return_tie_interval (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^5≤q) (hj : a z≤4*a (z-1)) :
    ∃ m, Q 2 q≤m*returnTieBill q z ∧
      2*(m*returnTieBill q z)*a (z-1)<Q 2 z*a z ∧
      Nat.gcd (a (2*z)) (a (z-1)) ∣ a (q-1)*a q := by
  obtain ⟨_,hh,_,_,ht⟩ := h.return_tie_row hz hb hs hf he hq hj (dvd_refl (z-1))
  obtain ⟨hd,m,hm⟩ := h.return_tie_bill hz hb hs hf he hq hj
  rw [Nat.mul_comm _ m] at hm
  exact ⟨m,hm ▸ hh,hm ▸ ht,hd⟩

theorem Peak.return_tie_residual_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^5≤q) (hj : a z≤4*a (z-1))
    (hu : (¬Nat.gcd (a (2*z)) (a (z-1)) ∣ a (q-1)*a q) ∨
      (∀ m, Q 2 q≤m*returnTieBill q z → Q 2 z*a z≤2*(m*returnTieBill q z)*a (z-1))) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  obtain ⟨m,hh,ht,hd⟩ := h.return_tie_interval hz (by omega) hs hf he hq hj
  exact Nat.not_le_of_lt ht (hu.resolve_left (not_not_intro hd) m hh)

end A211384Rounding
#print axioms A211384Rounding.Peak.return_tie_interval
#print axioms A211384Rounding.Peak.return_tie_residual_descent
