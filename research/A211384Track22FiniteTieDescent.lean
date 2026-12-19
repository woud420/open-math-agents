import A211384Track22FiniteTieOdd
import A211384Track22InterpTieEven
import A211384Track22FinitePackDescent

/-!
# Polynomial descent for all two-prime bases and the odd equality branch
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.earlier_tie_even_pair (h : Peak 2 q z) (hw : Widest 2 q z)
    (hz : 26≤z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (ho : 2∣z) (ht : ¬ThreeDistinct z) (hq : z<4*q) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent hz (fun hn=>odd_prime_not_even (prime_iff.mpr hn) (by omega) ho)
    (fun hf=>Nat.not_le_of_lt hq (h.tie_even_pair hw hz (by omega) hs hf ho ht))

theorem Peak.earlier_tie_power (h : Peak 2 q z) (hw : Widest 2 q z)
    (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hq : z<q)
    (hm : Q 2 z*packCeiling z^packHeight z≤a q)
    (ho : ¬2∣z ∨ ¬ThreeDistinct z ∨ Q 2 q<Q 2 z ∨ hasPower (Q 2 z)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  by_cases hv : 2∣z
  · rcases ho.resolve_left (by omega) with ht|hl|hu
    · have := h.tie_even_pair hw hz (by omega) hs hf hv ht
      omega
    · exact Nat.not_le_of_lt (h.pack_power_tie hz (by omega) hs hf he hl hq) hm
    have := hw.power_size h (fun hp=>hc (prime_iff.mp hp)) hu (by omega) (by omega) hs hf
    omega
  exact Nat.not_le_of_lt (h.pack_odd_power hz (by omega) hs hf he hv hq) hm

end A211384Rounding
#print axioms A211384Rounding.Peak.earlier_tie_even_pair
#print axioms A211384Rounding.Peak.earlier_tie_power
