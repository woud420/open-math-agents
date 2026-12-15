import A211384GlobalOnly109
import A211384GlobalSmallCycle

/-!
# Removing mixed products of one small prime and a high prime power
-/
namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

variable {k e : ℕ}

private theorem factor_term {d g : ℕ}
    (h : 0<d ∧ d≤2500000 ∧ g∣table5 d) : g∣a d := by
  rw [←table_eq _ h.1 h.2.1]
  exact h.2.2

theorem exclude101 (hk : 3≤k) (he : 5000000≤e) (hs : Smooth 113 e)
    (ha : (a (101*59^k)).Coprime (a e))
    (hi : e=101*59^k-1 ∨ e=101*59^k+1) : False := by
  have h₀ : 101*59∣101*59^k := Nat.mul_dvd_mul_left 101 (dvd_pow_self _ (by omega))
  have h₁ : 1547∣a (101*59) := factor_term (by decide +kernel)
  have h₂ := ha.symm.of_dvd_right (h₁.trans (term_dvd h₀))
  have h₃ : ¬5∣e := fun hd => absurd (Nat.eq_one_of_dvd_coprimes h₂
    ((show 7∣a 5 by decide).trans (term_dvd hd)) (by decide)) (by decide)
  obtain ⟨h₄,h₅,h₆,h₇⟩ := step59 he h₃ hi
  exact exclude59 he hs h₂ h₅ (exclude109 he hs h₂ h₆ h₄ h₇) h₄

private theorem residue {p c : ℕ} (hp : p≡1 [MOD 12]) (hc : c≡5 [MOD 12])
    (k : ℕ) : c*p^k%12=5 := by
  have h := hc.mul (hp.pow k)
  rw [one_pow,mul_one] at h
  exact h

theorem exclude35 {m : ℕ} (he : 5000000≤e) (hs : Smooth 113 e)
    (ha : (a m).Coprime (a e)) (hi : e=m-1 ∨ e=m+1)
    (hd : 35∣a m) (hm : m%12=5) : False := by
  have h := ha.symm.of_dvd_right hd
  have := exclude4 he hs h
  have := exclude6 he hs h
  omega

theorem exclude73 (hk : 3≤k) (he : 5000000≤e) (hs : Smooth 113 e)
    {c : ℕ} (hc : c=17 ∨ c=41) (ha : (a (c*73^k)).Coprime (a e))
    (hi : e=c*73^k-1 ∨ e=c*73^k+1) : False := by
  have h₀ : 73^3∣c*73^k := dvd_mul_of_dvd_right (pow_dvd_pow _ hk) c
  have h₁ : 35∣a (73^3) := factor_term (by decide +kernel)
  exact exclude35 he hs ha hi (h₁.trans (term_dvd h₀))
    (residue (by decide) (by rcases hc with rfl|rfl <;> decide) _)

theorem exclude113 (hk : 3≤k) (he : 5000000≤e) (hs : Smooth 113 e)
    (ha : (a (113*109^k)).Coprime (a e))
    (hi : e=113*109^k-1 ∨ e=113*109^k+1) : False := by
  have h₀ : 113*109^2∣113*109^k := Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))
  have h₁ : 35∣a (113*109^2) := factor_term (by decide +kernel)
  exact exclude35 he hs ha hi (h₁.trans (term_dvd h₀)) (residue (by decide) (by decide) _)

theorem pow73_sub (hk : 3≤k) (ha : (a (73^k)).Coprime (a (73^k-1))) : False := by
  have h₀ : 9∣73^k-1 := by
    have h : 73^k ≡ 1 [MOD 9] := by simpa using (show 73 ≡ 1 [MOD 9] by decide).pow k
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp h.symm
  have h₁ : 35∣a (73^3) := factor_term (by decide +kernel)
  have h₂ := h₁.trans (term_dvd (pow_dvd_pow _ hk))
  exact absurd (Nat.eq_one_of_dvd_coprimes ha ((show 5∣35 by decide).trans h₂)
    ((show 5∣a 9 by decide).trans (term_dvd h₀))) (by decide)

#print axioms exclude101
#print axioms exclude73
#print axioms exclude113
#print axioms pow73_sub
end A211384GreedyTable.Fifth
