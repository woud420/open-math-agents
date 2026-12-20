import A211384Track22OriginTall
import A211384Track22FiniteInterp

/-!
# Descent using the size of the drops or of the side moduli
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.earlier_small_falls (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test p q z).oneSided (a (z-1)+2))
    (hk : 2≤k) (ht : k≤slots p q z) (hy : 3*k<a (z-1))
    (hp : 2*Q p (z-1)≤k*Q p z) (hq : 2*Q q (z-1)≤k*Q q z) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  rcases h.drop_at hz hs hf (by omega) ht with hl|hr
  · exact Nat.not_lt_of_ge hp (hl.small hy)
  exact Nat.not_lt_of_ge hq (hr.small hy)

theorem Peak.earlier_tall (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 7*modulus (p*z)≤a (z-1)*a (p*z-1))
    (hq : 7*modulus (q*z)≤a (z-1)*a (q*z-1)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  exact (h.tall_either hz hs hf hh).elim (Nat.not_lt_of_ge hp) (Nat.not_lt_of_ge hq)

theorem Peak.earlier_block_fall (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hl : q*(z-1)≤ i) (hu : i < q*z) (hl' : p*(z-1)≤ j) (hu' : j < p*z)
    (hp : 7*Q p i≤Q p z*a (z-1)) (hq : 7*Q q j≤Q q z*a (z-1)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  rcases h.block_either hz hs hf hh with ha|ha
  · exact Nat.not_lt_of_ge hp (ha i hl hu)
  exact Nat.not_lt_of_ge hq (ha j hl' hu')

end A211384Rounding
#print axioms A211384Rounding.Peak.earlier_small_falls
#print axioms A211384Rounding.Peak.earlier_tall
#print axioms A211384Rounding.Peak.earlier_block_fall
