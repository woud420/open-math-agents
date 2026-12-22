import A211384Track22ActualFall

/-!
# A small divisor whose term cannot double at the last step
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem avoid_three (hv : v.Prime) : a (v*3) ≤ 2*a (v*3-1) := by
  by_cases ht : v=2
  · subst v; decide
  have hl := hv.two_le
  have hh := (two_low hv (by omega)).trans (term_mono (show 2*v ≤ v*3-1 by omega))
  by_contra! ha
  have hj := reset_modulus (by omega) ha
  have hd : modulus (v*3) ∣ a v*4 := by
    apply (part_spec _ _ _).mpr
    intro d hd hl' hf
    by_cases hs : v ∣ d
    · obtain ⟨k,hk⟩ := hs
      rw [hk] at hf hl' hd ⊢
      have hk' := (Nat.dvd_prime Nat.prime_three).mp (Nat.dvd_of_mul_dvd_mul_left hv.pos hf)
      have hm := Nat.lt_of_mul_lt_mul_left hl'
      rw [show k=1 by omega,Nat.mul_one]
      exact Nat.dvd_mul_right ..
    have hx := (hv.coprime_iff_not_dvd.mpr hs).symm.dvd_of_dvd_mul_left hf
    have hd' := divides hx
    rw [show a 3=4 by decide] at hd'
    exact hd'.trans (Nat.dvd_mul_left ..)
  have := Nat.le_of_dvd (Nat.mul_pos (positive hv.pos) (by decide : 0 < 4)) hd
  omega

theorem small_factor (h : FirstReturn p j) :
    ∃ z, z ∣ j ∧ 4 ≤ z ∧ z < j ∧ z*z ≤ 3*j ∧ a z ≤ 2*a (z-1) := by
  have hj := h.large
  have hn : ¬j.Prime := by
    intro hh
    have hs := prime_step (prime_iff.mpr hh) (by omega)
    have := h.rise
    have := positive (by omega : 0 < j-1)
    omega
  have hd := Nat.minFac_dvd j
  have hv := Nat.minFac_prime (by omega : j ≠ 1)
  have hv' := hv.two_le
  have hf := Nat.minFac_sq_le_self (by omega : 0 < j) hn
  rw [sq] at hf
  by_cases ht : 4 ≤ j.minFac
  · have hs := prime_step (prime_iff.mpr hv) (by omega)
    have := positive (show 0 < j.minFac-1 by omega)
    have h₀ := lt_index hv.one_lt hv.pos
    exact ⟨j.minFac,hd,ht,by omega,by omega,by omega⟩
  obtain ⟨w,hw⟩ := hd
  have hw' := (h.split hv hw.symm).1
  have hw₀ : ¬w.Prime := by
    intro hh
    have hb := h.rise
    rcases (show j.minFac=2 ∨ j.minFac=3 by omega) with he|he
    · have := avoid_two hh
      rw [he,Nat.mul_comm] at hw
      rw [hw] at hb;omega
    have := avoid_three hh
    rw [he,Nat.mul_comm] at hw
    rw [hw] at hb;omega
  have ha := Nat.minFac_prime (by omega : w ≠ 1)
  have hh := ha.two_le
  have hs := Nat.minFac_sq_le_self (by omega : 0 < w) hw₀
  rw [sq] at hs
  have hb := lt_index ha.one_lt ha.pos
  have hd' : w.minFac*j.minFac ∣ j := by
    rw [Nat.mul_comm]
    exact (Nat.mul_dvd_mul_left j.minFac (Nat.minFac_dvd w)).trans (dvd_of_eq hw.symm)
  have hl' := Nat.mul_lt_mul_of_pos_left (show w.minFac < w by omega) hv.pos
  rw [←hw,Nat.mul_comm] at hl'
  have h₁ : 4 ≤ w.minFac*j.minFac := Nat.mul_le_mul hh hv'
  refine ⟨_,hd',h₁,hl',?_,?_⟩
  · calc
      _ = j.minFac * (j.minFac * (w.minFac*w.minFac)) := by ring
      _ ≤ 3 * (j.minFac * w) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hs)
      _ = _ := by rw [←hw]
  rcases (show j.minFac=2 ∨ j.minFac=3 by omega) with he|he
  · rw [he]; exact avoid_two ha
  rw [he]; exact avoid_three ha

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.avoid_three
#print axioms A211384Rounding.LastFall.small_factor
