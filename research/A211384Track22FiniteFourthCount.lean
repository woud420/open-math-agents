import A211384Track22FiniteFourthMany

/-!
# Descent by the total number of primes without a multiplier bound at equal sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.root_equal (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (ht : ∀ r∈z.primeFactors,p^k<r) : 2*k+3<z.primeFactors.card := by
  have hp : 3≤p := by have := h.pair.left.large;have := h.pair.odd;omega
  have hv := (h.high_slot (by omega) hs hf hh).1
  have hr : 36≤Nat.sqrt z := Nat.le_sqrt.mpr (by omega)
  have hc := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hc
  exact h.root_two hz hs hf hh ht hp hc (by have := above (by omega : 1<Nat.sqrt z);omega)

theorem Peak.root_equal_descent (h : Peak p p z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (ht : ∀ r∈z.primeFactors,p^k<r) (hu : z.primeFactors.card≤2*k+3) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hc
  exact fun hf=>Nat.not_lt_of_ge hu (h.root_equal hz hs hf hh ht)

theorem Peak.root_many_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 3≤p) (ht : ∀ r∈z.primeFactors,p^k<r)
    (he : (3*multiplier (p*q*z)≤a (Nat.sqrt z) ∧ z.primeFactors.card≤3*k+3) ∨
      (Q p z*a (z-1)<b*Q p (z-1) ∧ Q q z*a (z-1)<c*Q q (z-1) ∧
        3*multiplier (p*q*z)*(b*c)≤a (Nat.sqrt z) ∧ z.primeFactors.card≤4*k+4)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  rcases he with ⟨hm,hu⟩|⟨hl,hr,hm,hu⟩
  · exact Nat.not_lt_of_ge hu (h.root_three hz hs hf hh ht hp hm)
  exact Nat.not_lt_of_ge hu (h.root_four hz hs hf hh ht hp hl hr hm)

end A211384Rounding
#print axioms A211384Rounding.Peak.root_equal
#print axioms A211384Rounding.Peak.root_equal_descent
#print axioms A211384Rounding.Peak.root_many_descent
