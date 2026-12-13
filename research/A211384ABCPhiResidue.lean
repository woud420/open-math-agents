import A211384ABCPhiDouble

/-!
# Congruences from the doubled terms

In the exceptional alternative the index is 11 modulo 24,
and the prime term is divisible by 16.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8000


theorem exceptional_residue {p : ℕ} (hp₅ : 5≤p) (hp : p.Prime)
    (h : 2*a (p+1)=3*a p) :
    p%24=11 ∧ 16∣a p := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have hx := OMA.A211384.prime_increment _ (by omega) hp
  have hy : 3∣a (p-1) := (show 3∣a 2 by decide).trans (term_dvd
    (show 2∣p-1 by omega))
  have h₀ : ¬ 3∣p := fun hd =>
    (hp.eq_one_or_self_of_dvd _ hd).elim (by decide) (by omega)
  have h₁ : ¬ 3∣p-1 := by
    intro hd
    have := (show 4∣a 3 by decide).trans (term_dvd hd)
    omega
  have h₂ : ¬ 4∣p-1 := by
    intro hd
    have := (show 2∣a 4 by decide).trans (term_dvd hd)
    omega
  have h₃ : ¬ 8∣p+1 := by
    intro hd
    have := (show 9∣a 8 by decide).trans (term_dvd hd)
    omega
  have hm : p%24=11 := by
    have h₅ : k=2*(k/2)+1 := by
      by_contra h'
      exact h₂ ⟨k/2,by omega⟩
    have h₆ : k/2=2*(k/4) := by
      by_contra h'
      exact h₃ ⟨k/4+1,by omega⟩
    have h₇ : k/4=3*(k/12)+1 := by
      have h₈ : k/4≠3*(k/12) := fun he => h₀ ⟨8*(k/12)+1,by omega⟩
      have h₉ : k/4≠3*(k/12)+2 := fun he => h₁ ⟨8*(k/12)+6,by omega⟩
      omega
    rw [show p=11+24*(k/12) by omega,Nat.add_mul_mod_self_left]
  have h₄ := (show 8∣a 12 by decide +kernel).trans (term_dvd (show 12∣p+1 from ⟨2*(p/24)+1,by omega⟩))
  exact ⟨hm,by omega⟩

#print axioms exceptional_residue
end A211384Bridge.Phi
