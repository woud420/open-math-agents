import A211384Track22ActualSixBill

/-!
# Parity and the exact cost of a last fall at the triple
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem half_price (hp : z.Prime) (he : 2 ∣ a z) : K 3 z ≤ 2 := by
  have hd : modulus (3*z) ∣ 2*a z := by
    apply (part_spec _ _ _).mpr
    intro d hd hl hf
    by_cases hs : 3 ∣ d
    · obtain ⟨k,hk⟩ := hs
      rw [hk] at hf hl hd ⊢
      have hk' := (Nat.dvd_prime hp).mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hf)
      have hm := Nat.lt_of_mul_lt_mul_left hl
      rw [show k=1 by omega,Nat.mul_one,show a 3=4 by decide]
      omega
    have hx := (Nat.prime_three.coprime_iff_not_dvd.mpr hs).symm.dvd_of_dvd_mul_left hf
    exact (divides hx).trans (Nat.dvd_mul_left ..)
  have h := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 2) (positive hp.pos)) hd
  rw [←pitch (by decide : 1 < 3) hp.pos] at h
  exact Nat.le_of_mul_le_mul_right h (positive hp.pos)

theorem FirstTilt.last_odd (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hu : Q 2 z ≤ Q 2 (3*z-1)) :
    ¬2 ∣ a z ∧ 2 ≤ Q 3 z-Q 3 (2*z) ∧ Q 3 z ≤ 3*Q 2 z := by
  have hv := h.six_options hp hu
  have hh := (h.six_left hu).2
  refine ⟨fun he => ?_,by omega,by omega⟩
  have := half_price hp he
  omega

theorem FirstTilt.six_early (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hi : 2 ∣ a z ∨ 3*a (2*z) < a (3*z)) :
    Q 2 (3*z-1) < Q 2 z ∧ ∀ b, 1 < b → b < z → Q 2 b < Q 2 z := by
  have hv : Q 2 (3*z-1) < Q 2 z := by
    by_contra! hs
    obtain ⟨ho,_,ha⟩ := h.last_odd hp hs
    have he := Nat.mul_le_mul_right (a z) ha
    rw [quot,Nat.mul_assoc,quot] at he
    omega
  exact ⟨hv,fun b hb hl => (h.six_before hb hl).2.1.trans_lt hv⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.half_price
#print axioms A211384Rounding.LastFall.FirstTilt.last_odd
#print axioms A211384Rounding.LastFall.FirstTilt.six_early
