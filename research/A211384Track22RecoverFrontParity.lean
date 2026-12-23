import A211384Track22RecoverFrontExact

/-!
# Excluding divisibility by four at the prime factor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem third_mod (hp : q.Prime) (he : 4 ∣ a q) :
    modulus (3*q) ≤ a q := by
  apply Nat.le_of_dvd (positive hp.pos)
  apply (part_spec _ _ _).mpr
  intro d hd hl hf
  by_cases hs : 3 ∣ d
  · obtain ⟨k,rfl⟩ := hs
    have hk := (Nat.dvd_prime hp).mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hf)
    have hm := Nat.lt_of_mul_lt_mul_left hl
    rw [show k=1 by omega,Nat.mul_one,show a 3=4 by decide]
    exact he
  exact divides ((Nat.prime_three.coprime_iff_not_dvd.mpr hs).symm.dvd_of_dvd_mul_left hf)

theorem FirstTilt.third_parity (h : FirstTilt n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 2*((2*z+2)/3) ≤ q) :
    ¬4 ∣ a q := by
  intro he
  have hv := h.third_price (by omega) (by omega : 1 < (2*z+2)/3) hu (by omega)
    ((third_mod hp he).trans (by rw [Nat.one_mul] : a q ≤ 1*a q))
  have hh := (h.loss_cost (by omega)).1
  rw [Nat.one_mul] at hv
  exact hv.not_ge ((term_mono (by omega : (2*z+2)/3 ≤ z)).trans (Nat.le_mul_of_pos_left _ hh))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.third_mod
#print axioms A211384Rounding.LastFall.FirstTilt.third_parity
