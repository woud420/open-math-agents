import A211384Track22SpreadAbsolute
import A211384Track22SpreadRiseTotal
import A211384Track22FiniteSpread

/-!
# A fixed range for the least prime and failure of the rounding test outside it
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def PrimeWindow (y : Nat) : Prop :=
  ∃ p, Factor y p ∧ (∀ r, Factor y r → p≤r) ∧ 19≤p ∧ p.log2<100000000000

theorem finite_absolute (b c : Nat) :
    ∃ w, ∀ n y, OddBand n b y → w≤y → y%3=1 → a y≤c*modulus y → PrimeWindow y := by
  obtain ⟨i,hi⟩ := finite_small b c
  obtain ⟨j,hj⟩ := finite_thirteen b c
  obtain ⟨k,hk⟩ := finite_one_seventeen b c
  rcases above_or_bounded with hg|⟨u,hu⟩
  · obtain ⟨u,hu⟩ := hg.spread_absolute b c
    refine ⟨u+i+j+k,?_⟩
    intro n y h hy hr hm
    obtain ⟨p,hp,hl,he⟩ := hu _ _ h (by omega) hr hm
    refine ⟨p,hp,hl,?_,he⟩
    have ht (r) (h₁ : r≤18) (h₂ : 1<r) :
        2∣r ∨ 3∣r ∨ 5∣r ∨ 7∣r ∨ 11∣r ∨ 13∣r ∨ 17∣r := by
      interval_cases r <;> decide
    have h₁ : ¬HasSmall y := fun hd=>Nat.not_lt_of_ge hm (hi _ _ h (by omega) hd)
    have h₂ : ¬13∣y := fun hd=>Nat.not_lt_of_ge hm (hj _ _ h (by omega) hd hr)
    have h₃ : ¬17∣y := fun hd=>Nat.not_lt_of_ge hm (hk _ _ h (by omega) hd hr)
    have h₄ := h.odd
    unfold HasSmall at h₁
    apply Nat.lt_of_not_ge
    intro hh
    rcases ht p hh hp.prime.large with hd|hd|hd|hd|hd|hd|hd <;>
      have := Nat.dvd_trans hd hp.dvd <;> omega
  refine ⟨u,?_⟩
  intro n y h hy
  have := hu n h.before
  have := h.low.2.1
  omega

theorem finite_absolute_failure (b : Nat) :
    ∃ t, ∀ q z, Peak 2 q z → ¬2∣z → Q 2 z≤b → t≤z → z%3=1 →
      ¬PrimeWindow z → share 2 q z (a (z-1)+2) →
      (∀ d, 0<d → ¬(test 2 q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  obtain ⟨u,hu⟩ := finite_absolute b 1
  refine ⟨u+3,?_⟩
  intro q z h ho hb ht hr hd hs
  have hz := h.base
  have hq := h.pair.right.large
  have hn := Nat.mul_lt_mul_of_pos_left (lt_index hq (by omega : 0<z)) (by decide : 0<2)
  rw [←Nat.mul_assoc] at hn
  have hy : OddBand (2*q*z) b z := ⟨h.before,⟨hz,hn,hb⟩,ho⟩
  have hx := h.crossing (by omega)
  apply hx.one_side hs
  intro he
  have := (hx.triple_reset hs (hx.reset he.1 he.2 proposal_pos)).2.1
  exact hd (hu _ _ hy (by omega) hr (by omega))

theorem finite_absolute_descent (b : Nat) :
    ∃ t, ∀ q z, Peak 2 q z → ¬2∣z → Q 2 z≤b → t≤z → z%3=1 →
      ¬PrimeWindow z → ¬Nat.Prime z → share 2 q z (a (z-1)+2) → Earlier (2*q*z) := by
  obtain ⟨t,ht⟩ := finite_absolute_failure b
  refine ⟨t+26,?_⟩
  intro q z h ho hb hz hr hd hc hs
  obtain ⟨hf,_⟩ := ht q z h ho hb (by omega) hr hd hs
  exact composite_from_failure h (by omega : 26≤z) (Nat.le_refl _) hc (one_dvd _) (hf _ (by decide))

end A211384Rounding
#print axioms A211384Rounding.finite_absolute
#print axioms A211384Rounding.finite_absolute_failure
#print axioms A211384Rounding.finite_absolute_descent
