import A211384Track22ActualSixBand

/-!
# Exact cancellation of two preceding quotients
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem near_cancel {f : ℕ} (hc : 6 < c) (hl : c ≤ b) (hu : b ≤ c+3)
    (hs : b ≤ u+1) (ho : c ≤ u) (hr : u ≤ c+2)
    (hf : f+3 = 2*u) (ht : b*f=s*c) : b=c ∧ s=f := by
  have h := Nat.dvd_mul_left c s
  rw [←ht] at h
  have h₁ : c ∣ (b-c)*f := by
    rw [Nat.sub_mul]
    exact Nat.dvd_sub h (Nat.dvd_mul_right ..)
  have h₂ : c ∣ (b-c)*(2*c) := (Nat.dvd_mul_left c 2).trans (Nat.dvd_mul_left ..)
  have h₃ : b=c := by
    by_contra! he
    have ha : b-c=1 ∨ b-c=2 ∨ b-c=3 := by omega
    have hh : 0 < f := by omega
    rcases ha with hv|hv|hv
    · rw [hv,Nat.one_mul] at h₁
      rcases (show f < 2*c ∨ 2*c < f by omega) with hf'|hf'
      · have := Nat.le_of_dvd (show 0 < 2*c-f by omega)
          (Nat.dvd_sub (Nat.dvd_mul_left _ 2) h₁)
        omega
      have := Nat.le_of_dvd (show 0 < f-2*c by omega)
        (Nat.dvd_sub h₁ (Nat.dvd_mul_left _ 2))
      omega
    · rw [hv] at h₁ h₂
      rcases (show 2*f < 2*(2*c) ∨ 2*(2*c) < 2*f by omega) with hf'|hf'
      · have := Nat.le_of_dvd (show 0 < 2*(2*c)-2*f by omega) (Nat.dvd_sub h₂ h₁)
        omega
      have := Nat.le_of_dvd (show 0 < 2*f-2*(2*c) by omega) (Nat.dvd_sub h₁ h₂)
      omega
    rw [hv] at h₁ h₂
    have := Nat.le_of_dvd (show 0 < 3*f-3*(2*c) by omega) (Nat.dvd_sub h₁ h₂)
    omega
  rw [h₃,Nat.mul_comm] at ht
  exact ⟨h₃,(Nat.eq_of_mul_eq_mul_right (by omega) ht).symm⟩

theorem FirstTilt.six_repeat (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z)
    (hc : Q 2 z ≤ Q 2 (z-1)+2) :
    Q 2 (3*(z-1)) = Q 2 (z-1) ∧ Q 3 (2*(z-1)) = Q 3 (z-1) := by
  obtain ⟨hl,hi,hh⟩ := h.six_pre_chain hp hz hu hf
  have hw := h.six_binary_bound hz
  have hy := (h.six_minimal_band hp hz hu hf).2.1
  have hv := (h.six_extra hp hz hu).2.1
  have hx := prime_step (prime_iff.mpr hp) (by omega)
  have ho : Q 2 (z-1) ≤ Q 2 z := by
    by_contra! hs
    have hj := Nat.mul_le_mul_right (a (z-1)) (show Q 2 z+1 ≤ Q 2 (z-1) by omega)
    rw [Nat.add_mul,Nat.one_mul,quot] at hj
    have hk := term_mono (show 2*(z-1) ≤ 2*z by omega)
    rw [←quot 2 z,hx,Nat.mul_add,Nat.mul_one] at hk
    omega
  exact near_cancel (by omega) hl (by omega) (hi.trans hh) ho hc (hf.trans hv)
    (switch_products 2 3 (z-1) (by omega))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.near_cancel
#print axioms A211384Rounding.LastFall.FirstTilt.six_repeat
