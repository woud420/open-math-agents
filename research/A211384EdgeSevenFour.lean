import A211384EdgeResidueFull

/-!
# A half-index restriction for the extra ratio at twice a prime
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {m N : ℕ}

theorem seven_four (hm : 14 ≤ m) (hp : m.Prime)
    (hv : mult 2 (2*m)=2) (hw : mult 2 (2*m-1)=3)
    (ha : 4*a (2*m)=7*a (2*m-1)+2) (ht : ¬3∣2*m-1)
    (hn : 4*m-2 < N) (he : ¬Earlier N) :
    mult 2 m=6 ∧ mult 3 m=8 ∧ mult 2 (m-1) ≤ 3 ∧ a m%7=3 := by
  have h₀ : m%3≠2 := by omega
  have h₁ := triple_eight hm hp (by omega : 3*m<N) he h₀
  have h₂ := increasing (show 3*m<2*(2*m-1) by omega)
  rw [mult_eq 2 (2*m-1),hw] at h₂
  have h₃ := (A211384Prong.twice_prime hp (by omega) hv (by omega)).1
  rw [mult_eq 2 m] at ha
  have h₄ : mult 2 m=6 := by
    rcases h₃ with h|h
    · rw [h] at ha
      omega
    exact h
  rw [h₄] at ha
  have h₅ := OMA.A211384.prime_increment m (by omega) hp
  have h₆ := (show 4∣a 3 by decide).trans (term_dvd (show 3∣m-1 by
    have h : ¬3∣m := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
    omega))
  have h₇ := (show 4∣a 3 by decide).trans (term_dvd (dvd_mul_right 3 m))
  rw [mult_eq 3 m] at h₇ h₁ h₂
  have h₈ : Nat.Coprime 4 (a m) := by
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2∣a m)).pow_left 2
  have h₉ := h₈.dvd_of_dvd_mul_right h₇
  have h₁₀ := Nat.le_of_mul_le_mul_right h₁ (pos _ hp.pos)
  have h₁₁ : mult 3 m=8 := by
    by_contra! h
    have := Nat.mul_le_mul_right (a m) (show 12 ≤ mult 3 m by omega)
    omega
  refine ⟨h₄,h₁₁,?_,by omega⟩
  have h₁₂ := increasing (show 2*(m-1)<2*m-1 by omega)
  rw [mult_eq 2 (m-1)] at h₁₂
  have h₁₃ := increasing.id_le (m-1)
  by_contra! h
  have := Nat.mul_le_mul_right (a (m-1)) (show 4 ≤ mult 2 (m-1) by omega)
  omega

end A211384Edge
#print axioms A211384Edge.seven_four
