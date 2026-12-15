import A211384EdgeReduced

/-!
# A half divisor and the only additional possible ratio
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {d w k : ℕ}

theorem partial_inverse (hk : 2 ≤ k) (hd : 1 < d) (hu : Bad (k*d))
    (hb : a (d-1) ∣ 2*(a (k*d-1)-a ((k-1)*d)))
    (hw : 2*rise k d ≡ 2*w [MOD a (d-1)]) :
    2*(a d*w) ≡ 2 [MOD a (d-1)] := by
  have h₀ := hu.2.2.2.2
  have h₁ := (rise_facts hk hd).2.1
  have h₂ := increasing (Nat.mul_lt_mul_of_pos_right (by omega : k-1 < k) (by omega : 0 < d))
  rw [mul_left_comm]
  apply (hw.symm.mul_left _).trans
  rw [mul_left_comm,mul_comm (a d)]
  symm
  apply (Nat.modEq_iff_dvd' (by omega)).mpr
  rwa [show 2*(rise k d*a d)-2=2*(a (k*d-1)-a ((k-1)*d)) by omega]

theorem partial_double (hd : 26 ≤ d) (hv : mult 2 d=2)
    (hi : 2*(a d*w) ≡ 2 [MOD a (d-1)]) (hw : w ≤ 2)
    (hl : 2*a d ≤ 5*a (d-1)) :
    (w=1 ∧ a d=2*a (d-1)+1 ∧ a d=M d ∧ mult 2 (d-1)=3 ∧ 2∣d) ∨
    (w=2 ∧ 4*a d=7*a (d-1)+2 ∧ a (d-1)%12=10 ∧
      mult 2 (d-1)=3 ∧ 2∣d ∧ ¬3∣d-1) := by
  have hy := increasing.id_le (d-1)
  have hx := increasing (show d-1 < d by omega)
  have h₃ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 d))
  rw [mult_eq 2 d,hv] at h₃
  have h₄ : ¬3∣a (d-1) := by
    intro h
    have h' := hi.of_dvd h
    have h'' := (show 3∣a d by omega).modEq_zero_nat.mul_right w
    rw [zero_mul] at h''
    have h''' := h''.mul_left 2
    rw [mul_zero] at h'''
    exact (by decide : ¬(0 ≡ 2 [MOD 3])) (h'''.symm.trans h')
  have h₅ : 2∣d := by
    by_contra h
    exact h₄ ((show 3∣a 2 by decide).trans (term_dvd (by omega)))
  have h₆ := double_order (by omega) hv hl h₄
  have h₇ := increasing (show 2*(d-1)<2*d by omega)
  rw [mult_eq 2 d,hv,mult_eq 2 (d-1),h₆] at h₇
  interval_cases w
  · rw [mul_zero,mul_zero] at hi
    have := Nat.le_of_dvd (by decide : 0<2-0) ((Nat.modEq_iff_dvd' (by decide)).mp hi)
    omega
  · rw [mul_one] at hi
    obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hi.symm
    have hz' : z<5 := by
      by_contra! hh
      have := Nat.mul_le_mul_left (a (d-1)) hh
      omega
    have ha : a d=2*a (d-1)+1 := by interval_cases z <;> omega
    left
    apply only_double hd hv _ (by decide) (.inl hl)
    rw [mul_one,ha]
    simp [Nat.ModEq]
  rw [mul_two] at hi
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hi.symm
  have hz' : z<10 := by
    by_contra! hh
    have := Nat.mul_le_mul_left (a (d-1)) hh
    omega
  have ha : 4*a d=7*a (d-1)+2 := by interval_cases z <;> omega
  right
  refine ⟨rfl,ha,by omega,h₆,h₅,?_⟩
  intro h
  have := (show 4∣a 3 by decide).trans (term_dvd h)
  omega

end A211384Edge
#print axioms A211384Edge.partial_inverse
#print axioms A211384Edge.partial_double
