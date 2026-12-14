import A211384GreedySmoothTower

/-!
# Exclusion by residues of the two surviving multipliers
-/

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

theorem test_dvd {n x y : ℕ} (hu : Bad n) (hx : x∣n) (hy : y∣n-1)
    (h : 0<x ∧ x≤2500000 ∧ 0<y ∧ y≤2500000 ∧ (table5 x).gcd (table5 y)≠1) : False := by
  obtain ⟨h₀,h₁,h₂,h₃,hg⟩ := h
  rw [table_eq _ h₀ h₁,table_eq _ h₂ h₃] at hg
  have hc : (a n).Coprime (a (n-1)) := by rw [hu.2.2.2.2];simp
  exact hg (((hc.of_dvd_left (term_dvd hx)).of_dvd_right (term_dvd hy)).gcd_eq_one)

theorem no29 {n k : ℕ} (hu : Bad n) (he : n=30413083*29^k) : False := by
  have h₁ : 36163∣n := by rw [he];exact dvd_mul_of_dvd_left (by decide) _
  have h₂ : 7∣n-1 := by
    have h₃ : n ≡ 1 [MOD 7] := by
      rw [he]
      simpa only [one_pow,mul_one] using (show 30413083 ≡ 1 [MOD 7] by decide).mul
        ((show 29 ≡ 1 [MOD 7] by decide).pow k)
    exact (Nat.modEq_iff_dvd' hu.1.le).mp h₃.symm
  exact test_dvd hu h₁ h₂ (by decide +kernel)

theorem only53 {n k : ℕ} (hu : Bad n) (he : n=86795291*53^k) : k%4=2 := by
  have h₁ : 30899∣n := by rw [he];exact dvd_mul_of_dvd_left (by decide) _
  have h₂ : ¬5∣n-1 := fun h => test_dvd hu h₁ h (by decide +kernel)
  have h₃ : ¬3∣n-1 := fun h => test_dvd hu h₁ h (by decide +kernel)
  have h₄ : n%15=(86795291*53^(k%4))%15 := by
    have h : 53^(4*(k/4)) ≡ 1 [MOD 15] := by
      rw [pow_mul]
      simpa only [one_pow] using (show 53^4 ≡ 1 [MOD 15] by decide).pow (k/4)
    have h' := (h.mul_left (53^(k%4))).mul_left 86795291
    rw [mul_one,←pow_add,Nat.mod_add_div,←he] at h'
    exact h'
  have : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases this with h|h|h|h <;> rw [h] at h₄ <;> norm_num at h₄ <;> omega

#print axioms no29
#print axioms only53
end A211384GreedyTable.Fifth
