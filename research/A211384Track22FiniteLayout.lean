import A211384Track22LayoutComplete
import A211384Track22FiniteEven
import A211384Track22FiniteFiveOnly

/-!
# Descent at a rough base without a lower bound on the second prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem finite_rough (b c : Nat) :
    ∃ t, ∀ n y, OddBand n b y → AllOver t y → c*modulus y<a y := by
  rcases above_or_bounded with hg|⟨w,h⟩
  · exact hg.large_no_reset b c
  refine ⟨w,?_⟩
  intro n y hy hh
  obtain ⟨p,hp,hd⟩ := prime_factor hy.low.1
  have := hh p ⟨hp,hd⟩
  have := Nat.le_of_dvd (by have := hy.low.1;omega : 0<y) hd
  have := h _ hy.before
  have := hy.low.2.1
  omega

theorem finite_four (b : Nat) :
    ∃ t, ∀ n x l, OddBand n b x → PrimesOver l t → l.prod∣x → l.length≤4 := by
  rcases above_or_bounded with hg|⟨w,h⟩
  · exact hg.large_four b
  refine ⟨w,?_⟩
  intro n x l hx hs hd
  obtain ⟨hl,hn,_⟩ := hx.low
  have := h n hx.before
  have hi := Nat.le_of_not_lt fun he => Nat.not_le_of_lt (show x<w by omega)
    (hs.lower he hd (by omega))
  omega

theorem finite_all_power (b : Nat) :
    ∃ w, ∀ n x p k, Prior n → 0<x → 2*x<n → Q 2 x≤b → IsPrime p → p^k∣x → k<w := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.all_power b
  refine ⟨u+1,?_⟩
  intro n x p k h hx hn _ hp hd
  have := hu n h
  have := Nat.le_of_dvd hx hd
  have := Nat.lt_two_pow_self (n:=k)
  have := Nat.pow_le_pow_left (by have := hp.large;omega : 2≤p) k
  omega

theorem finite_rough_failure (b : Nat) :
    ∃ t, ∀ q z, Peak 2 q z → ¬2∣z → Q 2 z≤b → AllOver t z →
      share 2 q z (a (z-1)+2) →
      (∀ d, 0<d → ¬(test 2 q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  obtain ⟨u,hu⟩ := finite_rough b 1
  refine ⟨u,?_⟩
  intro q z h ho hb ht hs
  have hz := h.base
  have hq := h.pair.right.large
  have hn := Nat.mul_lt_mul_of_pos_left (lt_index hq (by omega : 0<z)) (by decide : 0<2)
  rw [←Nat.mul_assoc] at hn
  have hy : OddBand (2*q*z) b z := ⟨h.before,⟨hz,hn,hb⟩,ho⟩
  have hh := hu _ _ hy ht
  rw [Nat.one_mul] at hh
  have hx := h.crossing (by omega)
  apply hx.one_side hs
  intro he
  have := (hx.triple_reset hs (hx.reset he.1 he.2 proposal_pos)).2.1
  omega

theorem finite_rough_descent (b : Nat) :
    ∃ t, ∀ q z, Peak 2 q z → ¬2∣z → Q 2 z≤b → AllOver t z →
      ¬Nat.Prime z → share 2 q z (a (z-1)+2) → Earlier (2*q*z) := by
  obtain ⟨t,ht⟩ := finite_rough_failure b
  refine ⟨t+26,?_⟩
  intro q z h ho hb hh hc hs
  obtain ⟨i,hi,hd⟩ := prime_factor h.base
  have := hh i ⟨hi,hd⟩
  have := Nat.le_of_dvd (by have := h.base;omega : 0<z) hd
  obtain ⟨hf,_⟩ := ht q z h ho hb (fun p hp => by have := hh p hp;omega) hs
  exact composite_from_failure h (by omega : 26≤z) (Nat.le_refl _) hc (one_dvd _) (hf _ (by decide))

end A211384Rounding
#print axioms A211384Rounding.finite_rough
#print axioms A211384Rounding.finite_four
#print axioms A211384Rounding.finite_all_power
#print axioms A211384Rounding.finite_rough_failure
#print axioms A211384Rounding.finite_rough_descent
