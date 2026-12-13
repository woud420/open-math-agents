import A211384ABCSequence

/-!
# Comparison with an earlier term at an arbitrary unit step

For d dividing n with d−1 dividing n−1, write Δ = a(d)−a(d−1).
A rational comparison
U a(n) = V a(d)^k forces U ≡ V Δ^k modulo a(d−1). Equality here
would force a(d) = a(d−1)+1 even without any factorization hypothesis.
-/

namespace A211384Bridge.Descent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter
set_option maxHeartbeats 1600000

def gap (d : ℕ) := a d-a (d-1)

theorem gap_pos {d : ℕ} (hd : 0<d) : 0<gap d :=
  Nat.sub_pos_of_lt (increasing (by omega))

theorem gap_add {d : ℕ} (hd : 0<d) : a (d-1)+gap d = a d :=
  Nat.add_sub_of_le (increasing.monotone (by omega))

theorem carry {n d k U V : ℕ} (hd : 1<d) (hdv : d∣n) (hd' : d-1 ∣ n-1)
    (hu : a n = a (n-1)+1) (hk : 0<k) (hv : 0<V)
    (he : U*a n = V*(a d)^k) :
    (a d = a (d-1)+1 ∧ a n = (a d)^k ∧ U=V) ∨
    U + a (d-1) ≤ V*(gap d)^k ∨ V*(gap d)^k + a (d-1) ≤ U := by
  have hgap := gap_add (d:=d) (by omega)
  have hgp := gap_pos (d:=d) (by omega)
  have h₀ : a n ≡ 1 [MOD a (d-1)] := by
    rw [hu]
    exact (Nat.modEq_zero_iff_dvd.mpr (term_dvd hd')).add_right 1
  have h₁ : a d ≡ gap d [MOD a (d-1)] := by
    nth_rw 1 [←hgap]
    simp [Nat.ModEq]
  have h₂ := ((h₀.mul_left U).symm.trans (by rw [he] : U*a n ≡ V*(a d)^k [MOD a (d-1)])).trans
    ((h₁.pow k).mul_left V)
  rw [mul_one] at h₂
  rcases lt_trichotomy U (V*(gap d)^k) with h|h|h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp h₂)
    exact .inr (.inl (by omega))
  · have h₃ : (gap d)^k*a n=(a d)^k := by
      apply Nat.eq_of_mul_eq_mul_left hv
      rwa [←mul_assoc,←h]
    have h₄ : gap d∣a d := (Nat.pow_dvd_pow_iff hk.ne').mp
      (show (gap d)^k∣(a d)^k by rw [←h₃];exact dvd_mul_right ..)
    have h₅ := (Nat.dvd_add_left (dvd_refl (gap d))).mp (hgap.symm ▸ h₄ :
      gap d ∣ a (d-1) + gap d)
    have h₆ := h₅.trans (term_dvd hd')
    have h₇ : gap d ∣ a n := h₄.trans (term_dvd hdv)
    have h₈ := Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h₆).mp (hu ▸ h₇ : gap d ∣ a (n-1)+1))
    rw [h₈,one_pow,one_mul] at h₃
    rw [h₈,one_pow,mul_one] at h
    exact .inl ⟨by omega,h₃,h⟩
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp h₂.symm)
    exact .inr (.inr (by omega))

#print axioms carry
end A211384Bridge.Descent
