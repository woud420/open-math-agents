import A211384GreedyOddShapes
import A211384GreedyStreamCheck

/-!
# Reduce odd smooth indices of arbitrary size to one executable check
-/

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

theorem beyond53_of_three {n : ℕ} (hu : Bad n) (ho : ¬2∣n) (h : 3∣a (53^4)) :
    Large 53 n := by
  apply large_iff.mpr
  intro hs
  obtain ⟨k,hk⟩ := smooth53_shape hu ho hs
  have h₁ : 53^4∣n := by
    rw [hk]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 53 (by omega)) _
  have h₂ := h.trans (term_dvd h₁)
  have h₃ := even_three (show 2∣n-1 by omega)
  have := hu.2.2.2.2
  omega

theorem check_yields (h : A211384StreamTest.check=true) :
    (∀ n : ℕ, n≤8000000 → 1<n → ¬n.Prime → (a n=a (n-1)+1 ↔ n=10 ∨ n=25)) ∧
    ∀ n : ℕ, 1<n → ¬n.Prime → ¬2∣n → Smooth 53 n →
      (a n=a (n-1)+1 ↔ n=25) := by
  obtain ⟨h₁,h₂⟩ := A211384StreamTest.check_sound (hint:=
    A211384StreamTest.readAt (A211384StreamTest.sieve 8000000)) h
  constructor
  · intro n hn hl hp
    by_cases he : n≤25
    · exact finite_claim _ (by omega) hl hp
    refine ⟨fun ha => ?_,exceptions⟩
    exact False.elim (h₂ _ (by omega) hn ⟨hl,hp,by omega,by omega,ha⟩)
  intro n hl hp ho hs
  refine ⟨fun h' => ?_,fun h' => exceptions (.inr h')⟩
  by_contra he
  have hu : Bad n := ⟨hl,hp,by omega,he,h'⟩
  exact large_iff.mp (beyond53_of_three hu ho ((by decide : 3∣6).trans h₁)) hs

#print axioms beyond53_of_three
#print axioms check_yields
end A211384GreedyTable.Fifth
