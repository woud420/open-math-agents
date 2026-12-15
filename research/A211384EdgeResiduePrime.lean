import A211384EdgeHalfResidue

/-!
# Descent at an odd predecessor with even term and doubling quotient three
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {d k N : ℕ}

theorem even_prime_predecessor (hd : 26 ≤ d) (he : 2∣d) (hp : (d-1).Prime)
    (hw : mult 2 (d-1)=3) (hy : 2∣a (d-1)) (hx : 2*a (d-1) ≤ a d)
    (hn : 2*d-2 < N) : Earlier N := by
  have h₀ := OMA.A211384.prime_increment (d-1) (by omega) hp
  rw [show d-1-1=d-2 by omega] at h₀
  have h₁ : ¬3∣d-2 := by
    intro h
    have := (by decide : 4∣a 3).trans (term_dvd h)
    omega
  have h₂ : ¬3∣d-1 := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have h₃ : 3∣2*d-3 := by
    have := Nat.div_add_mod d 3
    have ht := Nat.mod_lt d (by decide : 0<3)
    interval_cases d%3 <;> omega
  have h₄ := increasing (show d<2*(d-2) by omega)
  have h₅ := increasing (show 2*(d-2)<2*d-3 by omega)
  have h₆ := increasing (show 2*d-3<2*(d-1) by omega)
  rw [mult_eq 2 (d-2)] at h₄ h₅
  rw [mult_eq 2 (d-1),hw] at h₆
  have hl := increasing.id_le (d-2)
  have h₇ := mult_lower (show 0 < d-2 by omega) 2
  have h₈ : mult 2 (d-2)=3 := by
    by_contra! h
    rcases (show mult 2 (d-2)=2 ∨ 4 ≤ mult 2 (d-2) by omega) with h|h
    · rw [h] at h₄
      omega
    have := Nat.mul_le_mul_right (a (d-2)) h
    omega
  rw [h₈] at h₅
  have h₉ := (by decide : 4∣a 3).trans (term_dvd h₃)
  refine ⟨2*d-3,by omega,by omega,?_,by omega,by omega,?_⟩
  · exact fun h => ((Nat.dvd_prime h).mp h₃).elim (by omega) (by omega)
  rw [show 2*d-3-1=2*(d-2) by omega,mult_eq 2 (d-2),h₈]
  omega

end A211384Edge
#print axioms A211384Edge.even_prime_predecessor
