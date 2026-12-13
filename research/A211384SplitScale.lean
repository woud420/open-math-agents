import A211384SplitPair

/-!
# An explicit lower bound on the part of E outside r

For E=s r^f and V=r^e, reduction modulo E−1 gives
r^(e mod f) ≡ s^⌊e/f⌋(H+1). If s is too small, the exponent
quotient is at most three and the congruence lifts to equality.
-/

namespace A211384Split
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2400000

theorem scale {r e f F K H s : ℕ} (hr : 1<r) (hf : 0<f)
    (he : F+1=s*r^f) (hs : 1<s) (hc : s.Coprime r)
    (hk : 0<K) (hh : 0<H) (hv : (K*F+1)*H+1=r^e)
    (hb : r^e≤12*(F+1)^2*H^2) :
    F≤4*s^3*(H+1) := by
  by_contra! hu
  have hs₀ : 0<s := by omega
  have hm : e/f≤3 := by
    by_contra! hm
    have he' : 4*f≤e := (Nat.le_div_iff_mul_le hf).mp hm
    have h₁ : 4*s^2*H<F+1 := calc
      _ ≤ 4*s^3*(H+1) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs₀ (by decide))) (by omega)
      _ < _ := by omega
    have h₂ := Nat.pow_lt_pow_left h₁ (by decide : 2≠0)
    have h₃ : 12*(F+1)^2*H^2*s^4<(F+1)^4 := calc
      _ ≤ (F+1)^2*(4*s^2*H)^2 := by
        have hz := Nat.mul_le_mul_right ((F+1)^2*H^2*s^4) (by decide : 12≤16)
        nlinarith only [hz]
      _ < (F+1)^2*(F+1)^2 := Nat.mul_lt_mul_of_pos_left h₂ (by positivity)
      _ = _ := by ring
    apply h₃.not_ge
    calc
      _ = r^(4*f)*s^4 := by rw [he,mul_pow,mul_comm 4 f,pow_mul,mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by omega) he').trans hb)
  have h₀ : s*r^f ≡ 1 [MOD F] := by rw [←he];simp [Nat.ModEq]
  have h₁ : r^e ≡ H+1 [MOD F] := by
    rw [←hv]
    simpa using (((dvd_mul_left F K).modEq_zero_nat.add_right 1).mul_right H).add_right 1
  have h₂ : s^(e/f)*r^e ≡ r^(e%f) [MOD F] := by
    have h₃ := (h₀.pow (e/f)).mul_right (r^(e%f))
    rw [mul_pow,one_pow,one_mul,mul_assoc,←pow_mul,←pow_add,add_comm,
      Nat.mod_add_div] at h₃
    exact h₃
  have h₃ : r^(e%f)<F := by
    have hi := Nat.pow_lt_pow_right hr (Nat.mod_lt e hf)
    have h₅ : 1<r^f := one_lt_pow₀ hr hf.ne'
    have h₆ := Nat.mul_le_mul_right (r^f) (show 2≤s by omega)
    omega
  have h₄ : s^(e/f)*(H+1)<F :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right hs₀ hm).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0<4)))) hu
  have h₅ := (h₂.symm.trans (h₁.mul_left _)).eq_of_lt_of_lt h₃ h₄
  have h₆ : 0<e/f := by
    by_contra! hneg
    rw [Nat.eq_zero_of_le_zero hneg,pow_zero,one_mul] at h₅
    have h₇ : r^e=r^(e%f) := by rw [Nat.mod_eq_of_lt ((Nat.div_eq_zero_iff_lt hf).mp
      (Nat.eq_zero_of_le_zero hneg))]
    rw [h₇,h₅,add_mul,one_mul] at hv
    have := Nat.mul_pos (Nat.mul_pos hk (show 0<F by omega)) hh
    omega
  have hd : s∣r^(e%f) := by rw [h₅];exact dvd_mul_of_dvd_left (dvd_pow_self _ h₆.ne') _
  exact hs.ne' ((hc.pow_right _).eq_one_of_dvd hd)

#print axioms scale
end A211384Split
