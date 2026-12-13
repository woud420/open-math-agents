import Mathlib

/-!
# A further integral approximation by a square

Write E=A C⁶, W=B F⁶ and Σ=E+W. Then E ≡ −D and W ≡ D modulo H.
Writing E−W+2D=HL gives Σ=H(HL−D). The integer 2Σ−L
approximates 4√(EW) to first order. The square error has degree two
in L and DH, while the square itself is of size (H²L)².
-/

namespace A211384Sixth
set_option maxHeartbeats 2200000

theorem congruences {Y H E W D : ℕ} (hh : 1<H)
    (hu : D*(Y*H+1)=(H-1)*E)
    (hv : D*((Y+1)*H+1)=(H+1)*W) :
    H ∣ E+D ∧ W ≡ D [MOD H] ∧
    H*E + H*D = H*W + E + W := by
  have h₀ : (H-1)*E+E=H*E := by
    rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
  have h₁ : E+D + H*(D*Y) = H*E := by nlinarith only [h₀,hu]
  have h₂ : W + H*W = D + H*(D*(Y+1)) := by nlinarith only [hv]
  refine ⟨(Nat.dvd_add_left (dvd_mul_right ..)).mp (by rw [h₁]; exact dvd_mul_right ..),?_,?_⟩
  · exact Nat.ModEq.add_right_cancel
      ((dvd_mul_right H W).modEq_zero_nat.trans (dvd_mul_right H (D*(Y+1))).modEq_zero_nat.symm)
      (by rw [h₂])
  nlinarith only [h₁,h₂]

theorem square_error {Y H E W D : ℕ} (hh : 1<H) (hy : H≤Y+1) (hd : 0<D)
    (hu : D*(Y*H+1)=(H-1)*E)
    (hv : D*((Y+1)*H+1)=(H+1)*W) :
    ∃ L Z : ℕ, 0 < L ∧ 2*D ≤ H*L ∧ E+2*D=W+H*L ∧ E+W+H*D=H^2*L ∧
      Z+L=2*(E+W) ∧ E+W ≤ Z ∧
      Z^2+12*D*H*L=16*(E*W)+L^2+16*D^2 := by
  obtain ⟨h₁,h₂,he⟩ := congruences hh hu hv
  have hw : 0<W := by
    apply Nat.pos_of_mul_pos_left (a:=H+1)
    rw [←hv]
    positivity
  have hE : H*D ≤ E := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<H-1 by omega)
    rw [←hu,mul_comm D,←mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right H (show H-1 ≤ Y by omega)).trans (by omega))
  have hew : W ≤ E := by
    by_contra! h
    have hl := Nat.mul_lt_mul_of_pos_left h (show 0<H by omega)
    omega
  have h₃ : E+2*D ≡ W [MOD H] := by
    rw [show E+2*D=E+D+D by omega]
    simpa using h₁.modEq_zero_nat.add h₂.symm
  obtain ⟨L,hL⟩ := Nat.modEq_iff_dvd' (show W≤E+2*D by omega) |>.mp h₃.symm
  have h₄ : E+2*D=W+H*L := by omega
  have h₅ : E+W+H*D=H^2*L := by
    have hm := congrArg (H*·) h₄
    nlinarith only [hm,he]
  have h₆ : 2*D ≤ H*L := by omega
  have hl : 0<L := Nat.pos_of_mul_pos_left (show 0<H*L by omega)
  have h₇ : L ≤ E+W := by
    have hm := Nat.mul_le_mul_right L (show 2 ≤ H^2 by nlinarith)
    omega
  let Z := 2*(E+W)-L
  have hz : Z+L=2*(E+W) := by unfold Z;omega
  refine ⟨L,Z,hl,h₆,h₄,h₅,hz,by omega,?_⟩
  have h₈ := congrArg (·^2) hz
  have h₉ := congrArg (L*·) hz
  have h₁₀ := congrArg (L*·) h₅
  have h₁₁ := congrArg (·^2) h₄
  have h₁₂ := congrArg ((W+2*D)*·) h₄
  nlinarith only [h₈,h₉,h₁₀,h₁₁,h₁₂]

end A211384Sixth
