import A211384GreedyRiseDouble

/-!
# Only one possible small rise above the doubling threshold
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem double_edge {k d : ℕ} (hk : 2≤k) (hd : 26≤d) (hc : ¬d.Prime)
    (hu : Bad (k*d)) (he : d-1∣k*d-1) (hv : mult 2 d=2)
    (hs : rise k d≤2) (hl : 2*a d≤5*a (d-1)) (hm : ¬Earlier (k*d)) :
    rise k d=1 ∧ a d=2*a (d-1)+1 ∧ a d=M d ∧
      mult 2 (d-1)=3 ∧ a (d-1)%3=1 := by
  have h₀ : 2*a (d-1)<a d :=
    lt_of_not_ge fun h => hm (double_descent hk hd hu he hv hs h)
  obtain ⟨z,hz,h⟩ := aligned_inverse hk hd hc hu he hm
  have h₁ := (rise_facts hk (show 1<d by omega)).1
  have h₂ := pos _ (show 0<d-1 by omega)
  have h₃ : rise k d=1 ∧ a d=2*a (d-1)+1 := by
    rcases (show rise k d=1 ∨ rise k d=2 by omega) with hw|hw
    · rw [hw,mul_one] at h
      by_cases hh : z=1
      · rw [hh,one_mul] at h
        omega
      have := Nat.mul_le_mul_right (a (d-1)) (show 2≤z by omega)
      omega
    rw [hw,mul_two] at h
    by_cases hh : z≤2
    · have := Nat.mul_le_mul_right (a (d-1)) hh
      omega
    have := Nat.mul_le_mul_right (a (d-1)) (show 3≤z by omega)
    omega
  have h₄ := greedy d (by omega)
  obtain ⟨r,hr⟩ := modulus_dvd (show 3≤d by omega)
  have h₅ : a d=M d := by
    have h₆ := pos _ (show 0<d by omega)
    have h₇ : 0<r := Nat.pos_of_mul_pos_left (by omega : 0<M d*r)
    by_cases hh : r=1
    · simpa [hh] using hr
    have := Nat.mul_le_mul_left (M d) (show 2≤r by omega)
    omega
  have h₆ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 d))
  rw [mult_eq 2 d,hv] at h₆
  have h₇ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 (d-1)))
  rw [mult_eq 2 (d-1)] at h₇
  have h₈ := (Nat.prime_three.dvd_mul.mp h₇).resolve_right (by omega)
  have h₉ := mult_lower (show 0<d-1 by omega) 2
  refine ⟨h₃.1,h₃.2,h₅,?_,by omega⟩
  by_contra! hh
  have h₁₀ := Nat.mul_le_mul_right (a (d-1)) (show 6 ≤ mult 2 (d-1) by omega)
  rw [←mult_eq] at h₁₀
  have h₁₁ := increasing (show 2*(d-1)<2*d by omega)
  rw [mult_eq 2 d,hv] at h₁₁
  omega

end A211384Greedy
#print axioms A211384Greedy.double_edge
