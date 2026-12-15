import A211384EdgeEighty
import A211384GreedyBlockResidue

/-!
# An exceptional jump from one difference and an arbitrarily large rise
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {k d w : ℕ}

theorem difference_inverse (hk : 2 ≤ k) (hd : 1 < d) (hu : Bad (k*d))
    (hb : a (d-1) ∣ a (k*d-1)-a ((k-1)*d))
    (hw : rise k d ≡ w [MOD a (d-1)]) :
    a d*w ≡ 1 [MOD a (d-1)] := by
  have h₀ := hu.2.2.2.2
  have h₁ := (rise_facts hk hd).2.1
  have h₂ := increasing (Nat.mul_lt_mul_of_pos_right (by omega : k-1 < k) (by omega : 0 < d))
  apply (hw.symm.mul_left _).trans
  rw [mul_comm]
  symm
  apply (Nat.modEq_iff_dvd' (by omega)).mpr
  rwa [show rise k d*a d-1=a (k*d-1)-a ((k-1)*d) by omega]

theorem only_double (hd : 26 ≤ d) (hv : mult 2 d=2)
    (hi : a d*w ≡ 1 [MOD a (d-1)]) (hw : w ≤ 2)
    (hl : 2*a d ≤ 5*a (d-1) ∨ (2∣a (d-1) ∧ a d ≤ 3*a (d-1))) :
    w=1 ∧ a d=2*a (d-1)+1 ∧ a d=M d ∧ mult 2 (d-1)=3 ∧ 2∣d := by
  have hy := increasing.id_le (d-1)
  have hx := increasing (show d-1 < d by omega)
  have h₃ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 d))
  rw [mult_eq 2 d,hv] at h₃
  have h₄ : ¬3∣a (d-1) := by
    intro h
    have h' := hi.of_dvd h
    have h'' := (show 3∣a d by omega).modEq_zero_nat.mul_right w
    rw [zero_mul] at h''
    exact (by decide : ¬(0 ≡ 1 [MOD 3])) (h''.symm.trans h')
  have h₅ : 2∣d := by
    by_contra h
    exact h₄ ((show 3∣a 2 by decide).trans (term_dvd (by omega)))
  have h₆ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 (d-1)))
  rw [mult_eq 2 (d-1)] at h₆
  have h₇ := (Nat.prime_three.dvd_mul.mp h₆).resolve_right h₄
  have h₈ := mult_lower (show 0<d-1 by omega) 2
  have h₉ := increasing (show 2*(d-1)<2*d by omega)
  rw [mult_eq 2 d,hv,mult_eq 2 (d-1)] at h₉
  have h₁₀ : mult 2 (d-1)=3 := by
    by_contra! h
    have := Nat.mul_le_mul_right (a (d-1)) (show 6 ≤ mult 2 (d-1) by omega)
    omega
  rw [h₁₀] at h₉
  have ha : w=1 ∧ a d=2*a (d-1)+1 := by
    interval_cases w
    · rw [mul_zero] at hi
      have := (Nat.modEq_iff_dvd' (by decide)).mp hi
      have := Nat.le_of_dvd (by decide : 0<1-0) this
      omega
    · rw [mul_one] at hi
      obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hi.symm
      have hz' : z<3 := by
        by_contra! hh
        have := Nat.mul_le_mul_left (a (d-1)) hh
        omega
      interval_cases z <;> omega
    rw [mul_two] at hi
    obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hi.symm
    have hz' : z<6 := by
      by_contra! hh
      have := Nat.mul_le_mul_left (a (d-1)) hh
      omega
    interval_cases z <;> omega
  have hg := greedy d (by omega)
  obtain ⟨r,hr⟩ := modulus_dvd (show 3 ≤ d by omega)
  have hM : a d=M d := by
    by_cases h : r=1
    · simpa [h] using hr
    have hr' := Nat.pos_of_mul_pos_left (show 0 < M d*r by omega)
    have := Nat.mul_le_mul_left (M d) (show 2 ≤ r by omega)
    omega
  exact ⟨ha.1,ha.2,hM,h₁₀,h₅⟩

end A211384Edge
#print axioms A211384Edge.difference_inverse
#print axioms A211384Edge.only_double
