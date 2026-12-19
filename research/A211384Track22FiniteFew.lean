import A211384Track22MixedSupport
import A211384Track22FiniteEleven

/-!
# Descent with arbitrary exponents on up to four primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem finite_few (b c : Nat) :
    ∃ w, ∀ n y, OddBand n b y → w≤y → FourOrLess y → (7∣y ∨ 11∣y ∨ 13∣y) → c*modulus y<a y := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.mixed_four b c
  refine ⟨u,?_⟩
  intro n y h hy
  have := hu n h.before
  have := h.low.2.1
  omega

theorem finite_few_failure (b : Nat) :
    ∃ t, ∀ q z, Peak 2 q z → ¬2∣z → Q 2 z≤b → t≤z → FourOrLess z → (7∣z ∨ 11∣z ∨ 13∣z) →
      share 2 q z (a (z-1)+2) →
      (∀ d, 0<d → ¬(test 2 q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  obtain ⟨u,hu⟩ := finite_few b 1
  refine ⟨u,?_⟩
  intro q z h ho hb ht he hd hs
  have hz := h.base
  have hq := h.pair.right.large
  have hn := Nat.mul_lt_mul_of_pos_left (lt_index hq (by omega : 0<z)) (by decide : 0<2)
  rw [←Nat.mul_assoc] at hn
  have hy : OddBand (2*q*z) b z := ⟨h.before,⟨hz,hn,hb⟩,ho⟩
  have hh := hu _ _ hy ht he hd
  rw [Nat.one_mul] at hh
  have hx := h.crossing (by omega)
  apply hx.one_side hs
  intro he
  have := (hx.triple_reset hs (hx.reset he.1 he.2 proposal_pos)).2.1
  omega

theorem finite_few_descent (b : Nat) :
    ∃ t, ∀ q z, Peak 2 q z → ¬2∣z → Q 2 z≤b → t≤z → FourOrLess z → (7∣z ∨ 11∣z ∨ 13∣z) →
      share 2 q z (a (z-1)+2) → Earlier (2*q*z) := by
  obtain ⟨t,ht⟩ := finite_few_failure b
  refine ⟨t+26,?_⟩
  intro q z h ho hb hz he hd hs
  obtain ⟨hf,_⟩ := ht q z h ho hb (by omega) he hd hs
  have hc : ¬Nat.Prime z := fun he => by
    rcases hd with hd|hd|hd <;> rcases (Nat.dvd_prime he).mp hd with h|h <;> omega
  exact composite_from_failure h (by omega : 26≤z) (Nat.le_refl _) hc (one_dvd _) (hf _ (by decide))


end A211384Rounding
#print axioms A211384Rounding.finite_few
#print axioms A211384Rounding.finite_few_failure
#print axioms A211384Rounding.finite_few_descent
