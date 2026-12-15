import A211384EdgeMarks
import A211384GreedyOddMember

/-!
# Consequences for exceptional identities and scaled rises
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

theorem no_edge {d : ℕ} (hd : 2<d) (hl : d≤5000000) :
    a d≠2*a (d-1)+1 := by
  by_cases h : d≤25
  · exact (by decide +kernel : ∀ i : Fin 26, 2 < i.val → a i.val≠2*a (i.val-1)+1)
      ⟨d,by omega⟩ hd
  intro he
  have := (checked d (by omega) hl (by omega)).1
  omega

theorem large_prime {d : ℕ} (hd : 3≤d) (he : 2∣d) (ha : a d=2*a (d-1)+1) :
    5000000<d ∧ ¬4∣d ∧ A211384GreedyTable.Fifth.Large 131 d := by
  have h : 5000000<d := lt_of_not_ge fun hf => no_edge hd hf ha
  exact ⟨h,even_large he (by omega)
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2∣a d)).symm⟩

theorem large_inverse {d k : ℕ} (hk : 2≤k) (hd : 26≤d) (hl : d≤5000000)
    (hu : Bad (k*d)) (hg : 3*a (d-1)<2*a d)
    (h₀ : a (d-1)∣a (k*d-1)) (h₁ : a (d-1)∣a ((k-1)*d)) :
    a (d-1)<170*rise k d ∧ a (d-1)≤rise k d^2 := by
  have h := rise_residue hk (by omega : 1<d) hu h₀ h₁ dvd_rfl
  have h₂ := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (a (d-1)))).add_right (a d-a (d-1))
  rw [Nat.add_sub_of_le (increasing.monotone (by omega : d-1≤d)),zero_add] at h₂
  exact (checked d (by omega) hl hg).2.2 _ ((h₂.mul_right _).trans h)

theorem no_short {d k : ℕ} (hk : 2≤k) (hd : 26≤d) (hl : d≤5000000)
    (hu : Bad (k*d)) (hg : 3*a (d-1)<2*a d)
    (h₀ : a (d-1)∣a (k*d-1)) (h₁ : a (d-1)∣a ((k-1)*d))
    (hs : rise k d≤2) : False := by
  have := (large_inverse hk hd hl hu hg h₀ h₁).2
  have := Nat.pow_le_pow_left hs 2
  have h₀' : d-1≤a (d-1) := increasing.id_le _
  omega

end A211384Edge
#print axioms A211384Edge.no_edge
#print axioms A211384Edge.large_prime
#print axioms A211384Edge.large_inverse
#print axioms A211384Edge.no_short
