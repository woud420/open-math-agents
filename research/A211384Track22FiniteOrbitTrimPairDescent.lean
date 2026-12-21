import A211384Track22FiniteOrbitTrimPairLimit

/-!
# Descent at one or two surviving quotient primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_trim_pair_limit (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (ht : 0<t) (hd : (A211384Rounding.residual (Q q z) t).primeFactors.card≤2)
    (hl : t*a (z-1)<a (z-1)^(i-2)) :
    ∃ r∈z.primeFactors,∃ s∈z.primeFactors,r<s ∧ s<q ∧ r*s<27*q := by
  apply orbit_trim_pattern_pair _ (Nat.zero_lt_of_lt h.pair.right.large)
  exact h.orbit_trim_pattern hz hs hf hh hi hp hq hw ht hd (by simpa using hl)

theorem Peak.orbit_trim_pair_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (ht : 0<t) (hd : (A211384Rounding.residual (Q q z) t).primeFactors.card≤2)
    (hl : t*a (z-1)<a (z-1)^(i-2))
    (hu : ∀ r∈z.primeFactors,∀ s∈z.primeFactors,r<s → s<q → 27*q≤r*s) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨r,hr,s,hs',h₁,h₂,h₃⟩ := h.orbit_trim_pair_limit hz hs hf hh
    hi hp hq hw ht hd hl
  exact not_lt_of_ge (hu r hr s hs' h₁ h₂) h₃

theorem Peak.orbit_trim_power (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (ht : 0<t) (hl : t<a (z-1)^(i-2)) :
    2≤(A211384Rounding.residual (Q q z) t).primeFactors.card := by
  by_contra! hv
  obtain ⟨S,_,hS,⟨r,hr,s,hs',h₁,_⟩,_⟩ := h.orbit_trim_pattern hz hs hf hh hi
    hp hq hw ht (by omega : (A211384Rounding.residual (Q q z) t).primeFactors.card≤1)
    (by simpa using hl)
  exact h₁.ne (Finset.card_le_one.mp hS _ hr _ hs')

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_trim_pair_limit
#print axioms A211384Rounding.Peak.orbit_trim_pair_descent
#print axioms A211384Rounding.Peak.orbit_trim_power
