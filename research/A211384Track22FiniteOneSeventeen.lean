import A211384Track22OffsetLSevTotal
import A211384Track22FiniteSeventeen

/-!
# The residue-one case for every multiple of seventeen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem finite_one_seventeen (b c : Nat) :
    ∃ w, ∀ n y, OddBand n b y → w≤y → 17∣y → y%3=1 → c*modulus y<a y := by
  rcases above_or_bounded with hg|⟨w,hw⟩
  · exact hg.one_seventeen b c
  refine ⟨w,?_⟩
  intro n y h hy
  have := hw _ h.before
  have := h.low.2.1
  omega

theorem finite_one_seventeen_failure (b : Nat) :
    ∃ t, ∀ q z, Peak 2 q z → ¬2∣z → Q 2 z≤b → t≤z → 17∣z → z%3=1 →
      share 2 q z (a (z-1)+2) →
      (∀ d, 0<d → ¬(test 2 q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  obtain ⟨u,hu⟩ := finite_one_seventeen b 1
  refine ⟨u,?_⟩
  intro q z h ho hb ht hd hr hs
  have hz := h.base
  have hq := h.pair.right.large
  have hn := Nat.mul_lt_mul_of_pos_left (lt_index hq (by omega : 0<z)) (by decide : 0<2)
  rw [←Nat.mul_assoc] at hn
  have hy : OddBand (2*q*z) b z := ⟨h.before,⟨hz,hn,hb⟩,ho⟩
  have hh := hu _ _ hy ht hd hr
  rw [Nat.one_mul] at hh
  have hx := h.crossing (by omega)
  apply hx.one_side hs
  intro he
  have := (hx.triple_reset hs (hx.reset he.1 he.2 proposal_pos)).2.1
  omega

theorem finite_one_seventeen_descent (b : Nat) :
    ∃ t, ∀ q z, Peak 2 q z → ¬2∣z → Q 2 z≤b → t≤z → 17∣z → z%3=1 →
      share 2 q z (a (z-1)+2) → Earlier (2*q*z) := by
  obtain ⟨t,ht⟩ := finite_one_seventeen_failure b
  refine ⟨t+26,?_⟩
  intro q z h ho hb hz hd hr hs
  obtain ⟨hf,_⟩ := ht q z h ho hb (by omega) hd hr hs
  have hc : ¬Nat.Prime z := fun he => by
    rcases (Nat.dvd_prime he).mp hd with h|h <;> omega
  exact composite_from_failure h (by omega : 26≤z) (Nat.le_refl _) hc (one_dvd _) (hf _ (by decide))


end A211384Rounding
#print axioms A211384Rounding.finite_one_seventeen
#print axioms A211384Rounding.finite_one_seventeen_failure
#print axioms A211384Rounding.finite_one_seventeen_descent
