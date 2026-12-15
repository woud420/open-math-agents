import A211384ProngClimb

/-!
# When the doubling quotient falls to two
-/
namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem odd_source {n : ℕ} (hn : 8≤n) (hg : 3*a (n-1)<2*a n)
    (hv : mult 2 n=2) (ho : ¬2∣n) :
    ∃ d, d∣n ∧ 1<d ∧ d<n ∧ ¬d.Prime ∧ 3∣a d := by
  have h₀ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 n))
  rw [mult_eq 2 n,hv] at h₀
  have h₁ := (Nat.prime_three.dvd_mul.mp h₀).resolve_left (by decide)
  have h₂ : 3∣M n := by
    rcases low_multiplier (by omega) hg with h|h
    · rwa [←h]
    rw [h] at h₁
    exact (Nat.prime_three.dvd_mul.mp h₁).resolve_left (by decide)
  have h₃ : M n∣∏ d ∈ n.properDivisors, a d :=
    Finset.lcm_dvd (fun _ h => Finset.dvd_prod_of_mem a h)
  have h₄ : ∃ d ∈ n.properDivisors, 3∣a d := by
    by_contra! h
    have h₅ : Nat.Coprime 3 (∏ d ∈ n.properDivisors, a d) :=
      Nat.Coprime.prod_right (fun d hd => Nat.prime_three.coprime_iff_not_dvd.mpr (h d hd))
    exact Nat.prime_three.coprime_iff_not_dvd.mp h₅ (h₂.trans h₃)
  obtain ⟨d,hd,ha⟩ := h₄
  obtain ⟨h₅,h₆⟩ := Nat.mem_properDivisors.mp hd
  have hd' := Nat.pos_of_dvd_of_pos h₅ (by omega)
  have hd₀ : 1<d := by
    by_contra! h
    rw [show d=1 by omega] at ha
    exact (by decide : ¬3∣a 1) ha
  by_cases h : d=2
  · exact (ho (h ▸ h₅)).elim
  exact ⟨d,h₅,hd₀,h₆,fun hp => three_not_prime_term hp (by omega) ha,ha⟩

#print axioms odd_source
end A211384Prong
