import A211384Track22FiniteReturnTiePrice
import A211384Track22FiniteReturnTieLength

/-!
# Descent from a long divisor chain and a residue test at three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_tie_chain_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^5≤q) (hj : a z≤4*a (z-1))
    (hw : StrictBefore (2*q*z))
    (hu : Q 2 z*a z≤2*(Q 2 q+(z-1).primeFactorsList.length*
       Nat.gcd (Q 2 q) (Q z (q-1)))*a (z-1)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  have hv := Nat.prod_primeFactorsList (by omega : z-1≠0)
  have hp (r : Nat) (hr : r∈(z-1).primeFactorsList) : 1<r :=
    (Nat.prime_of_mem_primeFactorsList hr).one_lt
  exact Nat.not_le_of_lt (h.return_tie_chain hz (by omega) hs hf he hq hj hw hp hv.dvd) hu

/-- If the quotient at q is already paid for by the predecessor, every divisor
of the opposite edge witnesses an earlier equality. -/
theorem Peak.return_tie_equal (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^5≤q) (hj : a z≤4*a (z-1))
    (ha : Q 2 q∣Q z (q-1)) (hi : i∣z-1) : Q 2 (q*i)=Q 2 q := by
  obtain ⟨hl,hv,hw,hd,_⟩ := h.return_tie_row hz hb hs hf he hq hj hi
  rw [Nat.gcd_eq_left ha] at hd
  by_contra hn
  have := Nat.le_of_dvd (by omega) hd
  omega

theorem Peak.return_tie_third (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^5≤q) (hj : a z≤4*a (z-1))
    (ht : 3∣a (z-1)) :
    Q z (q-1)%3=1 ∧ ¬3∣Q 2 (q-1) ∧ 3∣Q 2 q := by
  obtain ⟨ho,hu,_,hm⟩ := h.return_tie_unit hz hb hs hf he hq hj
  have hq' : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<5)) hq
  have hp := threePrime.coprime_of_not_dvd (step_prime_term h.pair.right (by omega))
  have hd {x : Nat} (hh : 3∣a x) : 3∣Q x q :=
    hp.dvd_of_dvd_mul_right (by rw [quot];exact Nat.dvd_trans hh (divides (Nat.dvd_mul_right ..)))
  have hx := hd ht
  refine ⟨by omega,?_,hd (by decide : 3∣a 2)⟩
  intro ha
  have hv := Nat.dvd_gcd ha hx
  rw [(hm 2 (z-1) ho (dvd_refl _)).gcd_eq_one] at hv
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.return_tie_chain_descent
#print axioms A211384Rounding.Peak.return_tie_equal
#print axioms A211384Rounding.Peak.return_tie_third
