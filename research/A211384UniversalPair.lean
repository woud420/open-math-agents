import A211384UniversalOdd
import A211384UniversalEven

/-!
# Distinct prime factors on the side of a unit step with odd value
-/
namespace A211384Universal
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Greedy
open A211384GreedyTable.Fifth Finset

theorem odd_output {z w : ℕ} (hz : ¬2∣a z) (h : (a z).Coprime (a w))
    (hw : 2∣z ∨ 2∣w) :
    (upto z 966).card ≤ 7 ∧ (2∣z → (upto z 1118).card ≤ 6) := by
  have h₂ := (Nat.prime_two.coprime_iff_not_dvd.mpr hz).symm
  by_cases he : 2∣z
  · obtain ⟨m,rfl⟩ := he
    have h₀ := boundEven h₂
    have H : upto (2*m) 1118 ⊆ insert 2 (upto m 1118) := by
      intro p hp
      obtain ⟨hp,hL⟩ := mem_filter.mp hp
      obtain ⟨ht,hd,hm⟩ := Nat.mem_primeFactors.mp hp
      rcases ht.dvd_mul.mp hd with h|h
      · exact mem_insert.mpr (.inl ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h))
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ht,h,by omega⟩,hL⟩))
    have h₁ := (card_le_card H).trans (card_insert_le _ _)
    have h₃ : upto (2*m) 966 ⊆ upto (2*m) 1118 := fun p hp =>
      mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans (by decide)⟩
    have := card_le_card h₃
    exact ⟨by omega,fun _ => by omega⟩
  have h₁ : (a (1*z)).Coprime 6 := by
    rw [one_mul,show 6=2*3 by decide]
    exact h₂.mul_right (h.of_dvd_right (even_three (hw.resolve_left he)))
  exact ⟨boundOdd h₁,fun h => (he h).elim⟩

theorem bad_pair {n : ℕ} (hu : Bad n) :
    (upto n 966).card ≤ 7 ∨ (upto (n-1) 966).card ≤ 7 := by
  have h₀ := hu.2.2.2.2
  have h₁ : (a n).Coprime (a (n-1)) := by rw [h₀];simp
  by_cases h : 2∣a n
  · exact .inr (odd_output (by omega) h₁.symm (by omega)).1
  exact .inl (odd_output h h₁ (by omega)).1

end A211384Universal
#print axioms A211384Universal.bad_pair
