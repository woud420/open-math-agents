import A211384Track22MixedEleven
import A211384Track22FourBoundThirteenResult
import A211384Track22FiniteMixed

/-!
# Binary descent with a base divisible by eleven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem finite_four_thirteen (b c : Nat) :
    ∃ w, ∀ n p q r s, Prior n → IsPrime p → IsPrime q → IsPrime r → IsPrime s →
      3≤p → 3≤q → 3≤r → 3≤s → w≤p*(q*(r*s)) → 2*(p*(q*(r*s)))<n →
      13∣p*(q*(r*s)) → Q 2 (p*(q*(r*s)))≤b → c*modulus (p*(q*(r*s)))<a (p*(q*(r*s))) := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.four_thirteen b c
  refine ⟨u+1,?_⟩
  intro n p q r s h _ _ _ _ _ _ _ _ hx hn
  have := hu n h
  omega

theorem finite_eleven (b c : Nat) :
    ∃ w, ∀ n y, OddBand n b y → w≤y → 11∣y → c*modulus y<a y := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.mixed_eleven b c
  refine ⟨u,?_⟩
  intro n y h hy
  have := hu n h.before
  have := h.low.2.1
  omega

theorem finite_eleven_failure (b : Nat) :
    ∃ t, ∀ q z, Peak 2 q z → ¬2∣z → Q 2 z≤b → t≤z → 11∣z →
      share 2 q z (a (z-1)+2) →
      (∀ d, 0<d → ¬(test 2 q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  obtain ⟨u,hu⟩ := finite_eleven b 1
  refine ⟨u,?_⟩
  intro q z h ho hb ht hd hs
  have hz := h.base
  have hq := h.pair.right.large
  have hn := Nat.mul_lt_mul_of_pos_left (lt_index hq (by omega : 0<z)) (by decide : 0<2)
  rw [←Nat.mul_assoc] at hn
  have hy : OddBand (2*q*z) b z := ⟨h.before,⟨hz,hn,hb⟩,ho⟩
  have hh := hu _ _ hy ht hd
  rw [Nat.one_mul] at hh
  have hx := h.crossing (by omega)
  apply hx.one_side hs
  intro he
  have := (hx.triple_reset hs (hx.reset he.1 he.2 proposal_pos)).2.1
  omega

theorem finite_eleven_descent (b : Nat) :
    ∃ t, ∀ q z, Peak 2 q z → ¬2∣z → Q 2 z≤b → t≤z → 11∣z →
      share 2 q z (a (z-1)+2) → Earlier (2*q*z) := by
  obtain ⟨t,ht⟩ := finite_eleven_failure b
  refine ⟨t+26,?_⟩
  intro q z h ho hb hz hd hs
  obtain ⟨hf,_⟩ := ht q z h ho hb (by omega) hd hs
  have hc : ¬Nat.Prime z := fun he => by
    rcases (Nat.dvd_prime he).mp hd with h|h <;> omega
  exact composite_from_failure h (by omega : 26≤z) (Nat.le_refl _) hc (one_dvd _) (hf _ (by decide))

end A211384Rounding
#print axioms A211384Rounding.finite_four_thirteen
#print axioms A211384Rounding.finite_eleven
#print axioms A211384Rounding.finite_eleven_failure
#print axioms A211384Rounding.finite_eleven_descent
