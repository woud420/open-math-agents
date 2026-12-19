import A211384Track22MixedSize
import A211384Track22FiniteFew

/-!
# All odd multiples of three, five, seven and eleven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def HasSmall (x : Nat) := 3∣x ∨ 5∣x ∨ 7∣x ∨ 11∣x

theorem finite_small (b c : Nat) :
    ∃ w, ∀ n y, OddBand n b y → w≤y → HasSmall y → c*modulus y<a y := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · obtain ⟨u,hu⟩ := hg.mixed_seven b c
    obtain ⟨v,hv⟩ := hg.mixed_eleven b c
    obtain ⟨w,hw⟩ := hg.odd_small b c
    refine ⟨u+v+w,?_⟩
    intro n y h hy hd
    rcases hd with hd|hd|hd|hd
    · exact hw n y h.before (by omega) h.low.2.1 h.odd (.inl hd) h.low.2.2
    · exact hw n y h.before (by omega) h.low.2.1 h.odd (.inr hd) h.low.2.2
    · exact hu _ _ h (by omega) hd
    exact hv _ _ h (by omega) hd
  refine ⟨u,?_⟩
  intro n y h hy
  have := hu n h.before
  have := h.low.2.1
  omega

theorem finite_small_failure (b : Nat) :
    ∃ t, ∀ q z, Peak 2 q z → ¬2∣z → Q 2 z≤b → t≤z → HasSmall z →
      share 2 q z (a (z-1)+2) →
      (∀ d, 0<d → ¬(test 2 q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  obtain ⟨u,hu⟩ := finite_small b 1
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

theorem finite_small_descent (b : Nat) :
    ∃ t, ∀ q z, Peak 2 q z → ¬2∣z → Q 2 z≤b → t≤z → HasSmall z →
      share 2 q z (a (z-1)+2) → Earlier (2*q*z) := by
  obtain ⟨t,ht⟩ := finite_small_failure b
  refine ⟨t+26,?_⟩
  intro q z h ho hb hz hd hs
  obtain ⟨hf,_⟩ := ht q z h ho hb (by omega) hd hs
  have hc : ¬Nat.Prime z := fun he => by
    rcases hd with hd|hd|hd|hd <;> rcases (Nat.dvd_prime he).mp hd with h|h <;> omega
  exact composite_from_failure h (by omega : 26≤z) (Nat.le_refl _) hc (one_dvd _) (hf _ (by decide))



end A211384Rounding
#print axioms A211384Rounding.finite_small
#print axioms A211384Rounding.finite_small_failure
#print axioms A211384Rounding.finite_small_descent
