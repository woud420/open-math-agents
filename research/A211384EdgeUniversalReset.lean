import A211384EdgeSemiClosed
import A211384GreedyBlock

/-!
# An unaligned growth test immediately before an arbitrary unit step
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {n p q : ℕ}

theorem reset_of_jump (hn : 4 ≤ n) (ha : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1)) :
    a (n-1)=M (n-1) ∧ a (n-1)%6=5 ∧ (a (n-1)).Coprime 6 := by
  have h := greedy (n-1) (by omega)
  rw [show n-1-1=n-2 by omega] at h
  obtain ⟨k,hk⟩ := modulus_dvd (show 3 ≤ n-1 by omega)
  have h₁ : k<5 := by
    by_contra! hh
    have := Nat.mul_le_mul_left (M (n-1)) hh
    omega
  have h₂ : k=1 := by interval_cases k <;> omega
  rw [h₂,mul_one] at hk
  refine ⟨hk,by omega,?_⟩
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2∣a (n-1) by omega)).symm.mul_right
    (Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3∣a (n-1) by omega)).symm

theorem no_previous_power (hn : 4 ≤ n) (ha : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1)) (ho : ¬2∣n-1) (hp : p.Prime) (k : ℕ) :
    n-1 ≠ p^k := by
  intro h
  have h₀ := (reset_of_jump hn ha h₆ hj).1
  have h₁ := (odd_modulus (by omega : 1<n-1) ho hp h).1
  omega

theorem large_previous (hn : 4 ≤ n) (ha : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1)) (ho : ¬2∣n-1) (hp : p.Prime) (hq : q.Prime)
    (he : n-1=p*q) (hl : p ≤ q) :
    6269 ≤ p ∧ p < q ∧ 39306631 ≤ n := by
  have h₀ : p < q := by
    by_contra! h
    exact no_previous_power hn ha h₆ hj ho hp 2 (by rw [sq];rwa [←le_antisymm hl h] at he)
  obtain ⟨h₁,h₂,h₃⟩ := reset_of_jump hn ha h₆ hj
  rw [he] at h₁ h₂ h₃ ho
  have h₄ := odd_prime_mod hp (fun h => ho (dvd_mul_of_dvd_left h _))
  have h₅ := odd_prime_mod hq (fun h => ho (dvd_mul_of_dvd_right h _))
  obtain ⟨h₆',h₇⟩ := semi_exact hp hq h₁
  have h₈ := h₃.of_dvd_left (term_dvd (dvd_mul_right p q))
  have h₉ := Nat.gcd_mul_lcm (a p) (a q)
  rw [←h₆'] at h₉
  have h₁₀ := congrArg (· % 3) h₉
  rw [Nat.mul_mod,Nat.mul_mod (a p),h₄,h₅,show a (p*q)%3=2 by omega] at h₁₀
  have h₁₁ : ¬2∣(a p).gcd (a q) := fun h =>
    absurd (Nat.eq_one_of_dvd_coprimes h₈ (h.trans (Nat.gcd_dvd_left ..)) (by decide)) (by decide)
  have h₁₂ : 5 ≤ p := by
    have := hp.two_le
    by_contra! h
    have h₃' : p=2 ∨ p=3 := by interval_cases p <;> omega
    rcases h₃' with rfl|rfl
    · exact (by decide : ¬(a 2).Coprime 6) h₈
    · exact (by decide : ¬(a 3).Coprime 6) h₈
  rw [mul_comm] at h₇
  have h₁₃ := lower_table hp hq h₁₂ h₀ h₈ (g:=(a p).gcd (a q)) (by omega) h₇.symm
  have := Nat.mul_le_mul h₁₃ (show 6270 ≤ q by omega)
  exact ⟨h₁₃,h₀,by omega⟩

end A211384Edge
#print axioms A211384Edge.reset_of_jump
#print axioms A211384Edge.no_previous_power
#print axioms A211384Edge.large_previous
