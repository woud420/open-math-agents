import A211384SplitParity

/-!
# A lower bound on the ratio of two exponents

Suppose E=r^f, V=r^e and H+1<E−1. Reduction modulo E−1
determines H+1 as r^(e mod f). Cancelling E−1 then shows that
r−1 divides the number of terms in a geometric sum.
-/

namespace A211384Split
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2400000

theorem period_sum {r E H K m : ℕ} (hE : 1<E)
    (hd : r-1∣E-1) (hh : r-1∣H)
    (he : (H+1)*E^m=(E-1)*(H*K)+(H+1)) :
    r-1∣m := by
  have heq : E=E-1+1 := by omega
  have h₀ : E ≡ 1 [MOD r-1] := ((Nat.modEq_iff_dvd' (by omega)).mpr hd).symm
  have h₁ : H+1 ≡ 1 [MOD r-1] := by simpa using hh.modEq_zero_nat.add_right 1
  have hs (j : ℕ) : ∃ S : ℕ, E^j=(E-1)*S+1 ∧ S ≡ j [MOD r-1] := by
    induction j with
    | zero => exact ⟨0,by simp,Nat.ModEq.refl _⟩
    | succ j ih =>
      obtain ⟨s,h,h'⟩ := ih
      refine ⟨E*s+1,?_,by simpa using (h₀.mul h').add_right 1⟩
      rw [pow_succ,h]
      nlinarith only [heq]
  obtain ⟨S,hS,hS'⟩ := hs m
  have h₂ : (H+1)*S=H*K := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<E-1 by omega)
    rw [hS] at he
    nlinarith only [he]
  have h₃ := h₁.mul hS'
  rw [h₂,one_mul] at h₃
  exact Nat.modEq_zero_iff_dvd.mp (h₃.symm.trans (dvd_mul_of_dvd_left hh K).modEq_zero_nat)

theorem exponent_ratio {F K H r f e : ℕ} (hr : 1<r) (hf : 0<f)
    (hE : F+1=r^f) (hK : 0<K) (hH : 0<H) (hu : H+1<F)
    (h : (K*F+1)*H+1=r^e) :
    H+1=r^(e%f) ∧ r-1∣e/f ∧ (r-1)*f<e := by
  have h₀ : r^f ≡ 1 [MOD F] := by rw [←hE];simp [Nat.ModEq]
  have h₁ : r^e ≡ H+1 [MOD F] := by
    rw [←h]
    have hv := (dvd_mul_left F K).modEq_zero_nat
    simpa using ((hv.add_right 1).mul_right H).add_right 1
  have he : r^e=r^(e%f)*(r^f)^(e/f) := by
    rw [←pow_mul,←pow_add,Nat.mod_add_div]
  have h₂ : r^e ≡ r^(e%f) [MOD F] := by
    rw [he]
    simpa using (h₀.pow (e/f)).mul_left (r^(e%f))
  have h₃ : r^(e%f)<F := by
    have h₄ : r^(e%f)*r≤r^f := by
      rw [←pow_succ]
      exact Nat.pow_le_pow_right (by omega) (Nat.mod_lt _ hf)
    have h₅ := Nat.mul_le_mul_left (r^(e%f)) hr
    omega
  have h₄ := (h₁.symm.trans h₂).eq_of_lt_of_lt hu h₃
  have hd : r-1∣F := by
    have hg := Nat.pow_sub_one_dvd_pow_sub_one r (one_dvd f)
    simpa [←hE] using hg
  have hh : r-1∣H := by
    have hg := Nat.pow_sub_one_dvd_pow_sub_one r (one_dvd (e%f))
    simpa [←h₄] using hg
  have h₅ : (H+1)*(F+1)^(e/f)=F*(H*K)+(H+1) := by
    rw [h₄,hE,←he,←h,←h₄]
    ring
  have h₆ := period_sum (r:=r) (show 1<F+1 by omega) (by simpa using hd) hh
    (K:=K) (m:=e/f) (by simpa using h₅)
  have h₇ : 0<e/f := by
    by_contra! hneg
    rw [Nat.eq_zero_of_le_zero hneg,pow_zero,mul_one] at h₅
    have := Nat.mul_pos (show 0<F by omega) (Nat.mul_pos hH hK)
    omega
  have h₈ : 0<e%f := by
    by_contra! hneg
    rw [Nat.eq_zero_of_le_zero hneg,pow_zero] at h₄
    omega
  have h₉ := Nat.mul_le_mul_left f (Nat.le_of_dvd h₇ h₆)
  rw [mul_comm (r-1) f]
  exact ⟨h₄,h₆,by have := Nat.mod_add_div e f;omega⟩

#print axioms exponent_ratio
end A211384Split
