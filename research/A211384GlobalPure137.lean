import A211384GlobalNeighbour137

/-!
# Excluding the four pure prime powers from the smooth pair
-/
namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

private theorem pure73_sub {k e : ℕ} (hk : 3≤k) (hi : e+1=73^k)
    (ha : (a (73^k)).Coprime (a e)) : False := by
  have h₀ : 9∣e := by
    have h : 73^k ≡ 1 [MOD 9] := by simpa using (show 73 ≡ 1 [MOD 9] by decide).pow k
    rw [←hi] at h
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 h)
  have h₁ : 5∣a (73^3) := by rw [←table_eq _ (by decide) (by decide)];decide +kernel
  have h₂ := h₁.trans (term_dvd (pow_dvd_pow _ hk))
  exact absurd (Nat.eq_one_of_dvd_coprimes ha h₂
    ((show 5∣a 9 by decide).trans (term_dvd h₀))) (by decide)

theorem pure137 {p k e : ℕ} (hp : p∈[59,73,109,127]) (hk : 3≤k)
    (ho : 5000000≤p^k) (he : Smooth 137 e) (ha : (a (p^k)).Coprime (a e))
    (hi : p^k+1=e ∨ e+1=p^k) : False := by
  rcases hi with rfl|hi
  · exact large_iff.mp (large_add137 hp hk) he
  by_cases h : p=73
  · subst p
    exact pure73_sub hk hi ha
  have h₀ : p∈[59,109,127] := by simp at hp ⊢; tauto
  have h₁ : 4≤k := by
    by_contra! hh
    have h₂ : p≤127 := by simp at hp;omega
    have h₃ := Nat.pow_le_pow_left h₂ k
    have h₄ := h₃.trans (Nat.pow_le_pow_right (by decide : 0<127) (by omega : k≤3))
    omega
  exact large_iff.mp (large_sub137 h₀ h₁) (by rwa [←hi,Nat.add_sub_cancel])

#print axioms pure137
end A211384GreedyTable.Fifth
