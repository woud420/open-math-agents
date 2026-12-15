import A211384EdgeNine
import A211384GreedyDoubledStep
import A211384GlobalSharper

/-!
# A forced exact lcm immediately before a bad double
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {d m : ℕ}

theorem exact_before (hd : 3 ≤ d) (hu : Bad (2*d))
    (hv : mult 2 d=2) (he : a d=2*a (d-1)+1) :
    2∣d ∧ 3∣d-1 ∧ mult 2 (d-1)=3 ∧ a (d-1)%12=4 ∧
    a (2*d-1)=M (2*d-1) ∧ M (2*d-1)=4*a (d-1)+1 ∧
    (a (2*d-1)).Coprime 6 := by
  have h₀ := hu.2.2.2.2
  rw [mult_eq 2 d,hv] at h₀
  have h₁ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 d))
  rw [mult_eq 2 d,hv] at h₁
  have h₂ : 2∣d := by
    by_contra h
    have := even_three (show 2∣d-1 by omega)
    omega
  have h₃ : ¬3∣d := by
    intro h
    have := (show 4∣a 3 by decide).trans (term_dvd h)
    omega
  have h₄ : ¬3∣2*d-1 := by
    intro h
    have := (show 4∣a 3 by decide).trans (term_dvd h)
    omega
  have h₅ : 3∣d-1 := by
    have hx := Nat.mod_lt d (by decide : 0<3)
    have hy := Nat.div_add_mod d 3
    interval_cases d%3 <;> omega
  have h₆ := (show 4∣a 3 by decide).trans (term_dvd h₅)
  have h₇ := (doubled_edge_obstruction hd hu hv he).1
  obtain ⟨q,hq⟩ := modulus_dvd (show 3 ≤ 2*d-1 by omega)
  have h₈ : q=1 := by
    have h : q<4 := by
      by_contra! h
      have := Nat.mul_le_mul_left (M (2*d-1)) h
      omega
    interval_cases q <;> omega
  rw [h₈,mul_one] at hq
  refine ⟨h₂,h₅,double_order hd hv (by omega) (by omega),by omega,hq,by omega,?_⟩
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2∣a (2*d-1) by omega)).symm.mul_right
    (Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3∣a (2*d-1) by omega)).symm

theorem reset_factors (hd : 3 ≤ d) (hu : Bad (2*d))
    (hv : mult 2 d=2) (he : a d=2*a (d-1)+1) :
    d%12=10 ∧ A211384GreedyTable.Fifth.Large 97 (d-1) ∧ A211384GreedyTable.Fifth.Large 163 d ∧ 5000000 < d := by
  obtain ⟨he',h₀,_,_,_,_,_⟩ := exact_before hd hu hv he
  obtain ⟨hl,h₁,_⟩ := large_prime hd he' he
  have h₂ : (a (d-1)).Coprime (a d) := by
    rw [he,Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one, add_comm _ 1,mul_comm 2,Nat.gcd_add_mul_left_left]
    simp
  obtain ⟨h₃,h₄,_⟩ := both_large (by omega) he' (by omega) (by omega) h₂ h₀
  exact ⟨by omega,h₃,h₄,hl⟩

end A211384Edge
#print axioms A211384Edge.exact_before
#print axioms A211384Edge.reset_factors
