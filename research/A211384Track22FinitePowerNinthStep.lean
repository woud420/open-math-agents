import A211384Track22FinitePowerNinth

/-!
# Strict growth at the cube when the ninth power is small

Here the top term need not be a prime power. The requirement on g
is exactly that g³ divide X. In the prime-power application this
will follow from the repeated divisor argument.
-/

namespace A211384Rounding.PowerLoss

variable {p g E A h B X : ℕ}

theorem ninth_mod (hx : 1 < X) (he : E*g^3=X) (hb : B+h=g*X^3)
    (hh : 0 < h) (hd : B ∣ X^10-1) : ∃ z, E*h^3=z*B+1 := by
  have h₀ := one_lt_pow₀ hx (by decide : 10 ≠ 0)
  have h₁ : h ≡ g*X^3 [MOD B] := by
    rw [← hb]
    exact (Nat.modEq_iff_dvd' (Nat.le_add_left ..)).mpr
      (by rw [Nat.add_sub_cancel])
  have h₂ := (h₁.pow 3).mul_left E
  rw [mul_pow,← Nat.mul_assoc,he,← pow_mul,← pow_succ',show 3*3+1=10 by decide] at h₂
  have h₃ := h₂.trans ((Nat.modEq_iff_dvd' h₀.le).mpr hd).symm
  have he₁ := Nat.pos_of_mul_pos_right (show 0 < E*g^3 by omega)
  have h₅ := Nat.mul_pos he₁ (Nat.pow_pos (n:=3) hh)
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' h₅).mp h₃.symm
  exact ⟨z, by rw [Nat.mul_comm z B];omega⟩

theorem ninth_strict (hp : p.Prime) (hp₃ : 3 ≤ p)
    (hg : 1 < g) (hd : g^3 ∣ a p)
    (ha : a (p^2) = g * a p^2)
    (hb : a (p^2-1) = g * (a p^2-1))
    (hz : a (p^9) = a p^10) (hu : a (p^9) = a (p^9-1)+1) :
    g * a p^3 ≠ a (p^3) := by
  intro ht
  have hg' : g < a p := by
    have h₁ : g < g^3 := by simpa using Nat.pow_lt_pow_right hg (by decide : 1 < 3)
    exact h₁.trans_le (Nat.le_of_dvd (positive hp.pos) hd)
  have hdg := Nat.dvd_trans (dvd_pow_self g (by decide : 3 ≠ 0)) hd
  obtain ⟨y,hy,hy',hy₁⟩ := short_jump hp hp₃ (by decide : 2 ≤ 2)
    hdg hg' ha hb ht.symm
  rw [show 2+1=3 by decide] at hy₁
  have hdv := divides (Nat.pow_sub_one_dvd_pow_sub_one p (by decide : 3 ∣ 9))
  rw [show a (p^9-1)=a p^10-1 by omega] at hdv
  obtain ⟨E,he⟩ := hd
  have h₀ : E*g^3 = a p := by rw [Nat.mul_comm,←he]
  obtain ⟨z,hz'⟩ := ninth_mod (hp.one_lt.trans (above hp.one_lt)) h₀ hy₁ (by omega) hdv
  exact ninth_arith hg hg' hy hy' rfl hy₁ h₀ hz'

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.ninth_strict
