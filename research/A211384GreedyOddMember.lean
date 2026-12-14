import A211384GreedySmoothBounds

/-!
# Large prime factors next to an arbitrary unit step
-/

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

def Large (b n : ℕ) := ∃ p : ℕ, p.Prime ∧ p∣n ∧ b<p

theorem large_iff {b n : ℕ} : Large b n ↔ ¬Smooth b n := by
  simp only [Large,Smooth,not_forall,not_le,exists_prop]

theorem large_weaken {s b n : ℕ} (hs : s≤b) (h : Large b n) : Large s n := by
  obtain ⟨p,hp,hd,hl⟩ := h
  exact ⟨p,hp,hd,hs.trans_lt hl⟩

theorem even_three {e : ℕ} (he : 2∣e) : 3∣a e := by
  rw [←show a 2=3 by decide]
  exact term_dvd he

theorem four_even {e : ℕ} (he : 4∣e) : 2∣a e :=
  (show 2∣a 4 by decide).trans (term_dvd he)

theorem even_large {e : ℕ} (he : 2∣e) (hl : 649522<e)
    (ha : (a e).Coprime 2) : ¬4∣e ∧ Large 131 e := by
  have h₀ : ¬4∣e := fun h =>
    absurd (Nat.eq_one_of_dvd_coprimes ha (four_even h) dvd_rfl) (by decide)
  obtain ⟨t,ht⟩ := he
  refine ⟨h₀,large_iff.mpr fun h => ?_⟩
  have h₁ := bound131 (by omega : 0<t) (by omega) (h.of_dvd (by rw [ht];exact dvd_mul_left ..))
    (ht ▸ ha)
  omega

theorem opposite {o e : ℕ} (ho : ¬2∣o) (he : 2∣e)
    (ho' : 4890467<o) (he' : 649522<e) (ha : (a o).Coprime (a e)) :
    (2∣a e → Large 53 o) ∧ (o%4=3 → Large 41 o) ∧
      (Large 53 o ∨ (¬4∣e ∧ Large 131 e)) := by
  have h₀ := ha.of_dvd_right (even_three he)
  have h₁ (h : 2∣a e) : Large 53 o := by
    have h₂ : (a o).Coprime 6 := by
      rw [show 6=2*3 by decide]
      exact (ha.of_dvd_right h).mul_right h₀
    exact large_iff.mpr (fun hs => ho'.not_ge
      ((bound53 (by omega) ho hs h₂).trans (by decide)))
  refine ⟨h₁,fun h => large_iff.mpr (fun hs => ho'.not_ge (bound41 h hs h₀)),?_⟩
  by_cases h : 2∣a e
  · exact .inl (h₁ h)
  exact .inr (even_large he he' (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr h).symm)

theorem large_pair {n : ℕ} (hu : Bad n) :
    (¬2∣n → Large 41 n ∧ (4∣n-1 → Large 53 n)) ∧
    (4∣n → Large 53 (n-1)) ∧
    (Large 53 n ∨ Large 53 (n-1)) := by
  have h₀ : 5000000<n := lt_of_not_ge fun h => bounded _ h hu
  have h₁ : (a n).Coprime (a (n-1)) := by rw [hu.2.2.2.2];simp
  by_cases h : 2∣n
  · obtain ⟨h₂,_,h₄⟩ := opposite (by omega) h (by omega) (by omega) h₁.symm
    exact ⟨fun he => False.elim (he h),fun he => h₂ (four_even he),
      h₄.elim Or.inr (fun he => .inl (large_weaken (by decide) he.2))⟩
  obtain ⟨h₂,h₃,h₄⟩ := opposite h (by omega) (by omega) (by omega) h₁
  refine ⟨fun _ => ⟨?_,fun he => h₂ (four_even he)⟩,fun he => by omega,
    h₄.imp_right (fun he => large_weaken (by decide) he.2)⟩
  by_cases he : 4∣n-1
  · exact large_weaken (by decide) (h₂ (four_even he))
  exact h₃ (by omega)

#print axioms opposite
#print axioms large_pair
end A211384GreedyTable.Fifth
