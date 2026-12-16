import A211384UniversalFive
import A211384TenthSample

/-!
# Three possible pairs at a large jump with predecessor 25q
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {s q d : ℕ}

theorem five_large_grid (hu : Bad (2*d)) (hv : mult 2 d=2)
    (hq : q.Prime) (hs : s=5*q) (h : 2*d-1=5*s)
    (hj : 5*a (2*d-2)<4*a (2*d-1)) :
    2^128<s ∧ 2*a d=31*a s+1 ∧ 5*a (2*d-2)<124*a s ∧
    (mult 3 s=16 ∨ mult 3 s=20) ∧ (mult 4 s=18 ∨ mult 4 s=24) := by
  have h₀ : 5000000 < 2*d := lt_of_not_ge fun hh => bounded _ hh hu
  have hx : a (2*d)=2*a d := by rw [mult_eq 2 d,hv]
  have hy := hu.2.2.2.2
  have hz := even_three (dvd_mul_right 2 d)
  obtain ⟨hM,_,hc⟩ := reset_of_jump (by omega) hy (by omega) hj
  rw [h] at hM hc hj hy
  have hh := (five_ratio hq hs hM).1
  have h₁ := hc.of_dvd_left (term_dvd (dvd_mul_left s 5))
  have h₃ := increasing (show d<3*s by omega)
  have h₄ := increasing (show 3*s<4*s by omega)
  have h₅ := increasing (show 4*s<2*d-2 by omega)
  have hl : 2^128 < s := by
    by_contra! hl
    have := forty_three (by omega : 200 ≤ s) hl
    omega
  have h₇ : 4∣mult 3 s := by
    have ht := (by decide : 4∣a 3).trans (term_dvd (dvd_mul_right 3 s))
    rw [mult_eq 3 s] at ht
    exact ((h₁.symm.of_dvd_left (by decide : 2∣6)).pow_left 2).dvd_of_dvd_mul_right ht
  have h₈ : 6∣mult 4 s := by
    have ht := (by decide : 6∣a 4).trans (term_dvd (dvd_mul_right 4 s))
    rw [mult_eq 4 s] at ht
    exact h₁.symm.dvd_of_dvd_mul_right ht
  have ht₃ := Nat.lt_of_mul_lt_mul_right (show 15*a s < mult 3 s*a s by rw [←mult_eq];omega)
  have ht₄ := Nat.lt_of_mul_lt_mul_right (show mult 4 s*a s<25*a s by rw [←mult_eq];omega)
  rw [mult_eq 3 s,mult_eq 4 s] at h₄
  have := Nat.lt_of_mul_lt_mul_right h₄
  exact ⟨hl,by omega,by omega,by omega,by omega⟩

end A211384Edge
#print axioms A211384Edge.five_large_grid
