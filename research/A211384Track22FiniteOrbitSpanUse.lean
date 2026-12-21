import A211384Track22FiniteOrbitSpanClose

/-!
# Using the small forced pair to remove the square root from the side threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OrbitPair (x k : Nat) :=
  ∃ r s, Factor x r ∧ Factor x s ∧ 2<s ∧ s<r ∧ r<2*s ∧ r≤2^k

theorem Peak.orbit_span_use (h : Peak p q (2*x)) (hz : 27≤(2*x))
    (hs : (test p q (2*x)).oneSided (a ((2*x)-1)+2)) (hf : (test p q (2*x)).fits (a ((2*x)-1)+2))
    (hh : a ((2*x)-1)<2*(slots p q (2*x)+1))
    (hi : 2≤ i) (hp : 32*(4*i)^2≤p) (hq : 32*(4*i)^2≤q)
    (hw : 8*(4*i)≤2*x-1) (hb : 192*2^k*i≤q) (ht : OrbitPair x k) :
    a (2*x-1)^(i-2)*Nat.gcd (a (q*x)) (a (2*x))≤trimFuel q (2*x) x := by
  obtain ⟨r,s,⟨hr,hu⟩,⟨hr',hv⟩,h₁,h₂,h₃,h₄⟩ := ht
  have ha := h.orbit_pair_boost hi hp hq (by omega : 2*x-1<2*x)
    (by rw [show 2*x-(2*x-1)=1 by omega,Nat.mul_one];exact hw)
    (odd_prime_not_even hr (by omega)) (odd_prime_not_even hr' h₁)
    hu hv h₂ h₃.le
    (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₄)) hb)
  have h₅ := Nat.mul_le_mul_right (a (q*x)) ha
  rw [Nat.mul_assoc (a _^_),quot,Nat.mul_left_comm 2 q] at h₅
  obtain ⟨hn,_,he⟩ := h.step_resets (by omega) (by omega) hs hf
  have h₆ := h.modulus_square_high hz hs hf hh
  rw [←hn] at h₆
  exact orbit_trim_cost (Nat.dvd_mul_left x 2) (by omega) (by omega) h.pair.right h₆.le hi h₅ he

theorem Peak.orbit_span_close_descent (h : Peak p q (2*x)) (hz : 27≤(2*x))
    (hc : ¬Nat.Prime (2*x))
    (hs : (test p q (2*x)).oneSided (a ((2*x)-1)+2))
    (hh : a ((2*x)-1)<2*(slots p q (2*x)+1))
    (hi : 2≤ i) (hp : 32*(4*i)^2≤p) (hq : 32*(4*i)^2≤q)
    (hw : 8*(4*i)≤2*x-1) (hb : 192*2^k*i≤q)
    (hk : 1<k) (hl : Nat.log 2 x<k*k)
    (hm : (3*multiplier (p*q*(2*x)))^2≤a x.sqrt)
    (ht : trimFuel q (2*x) x<a (2*x-1)^(i-2)*Nat.gcd (a (q*x)) (a (2*x))) :
    FailedComposite p q (2*x) ∧ Earlier (p*q*(2*x)) :=
  h.test_descent (by omega) hc fun hf=>not_lt_of_ge
    (h.orbit_span_use hz hs hf hh hi hp hq hw hb (h.orbit_span_close hz hs hf hh hk hl hm)) ht

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_span_use
#print axioms A211384Rounding.Peak.orbit_span_close_descent
