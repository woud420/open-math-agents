import Mathlib

/-!
# Separation between unequal sixth-power twists

The two coefficients may be arbitrary, provided their ratio is
unchanged between two solutions. A change in H forces a change
of rational approximant. The error incurred by replacing the
ratio by (H+1)/(H−1) is strictly below 1/H².
-/

namespace A211384Sixth
set_option maxHeartbeats 1500000

private def peak (H : ℚ) : ℚ := (H+1)/(H-1)

private def ratio (H X : ℚ) : ℚ :=
  (H+1)*((X-1)*H+1)/((H-1)*(X*H+1))

private theorem approx {H X : ℚ} (hh : 2 ≤ H) (hx : 3*H^2 ≤ X) :
    1 < ratio H X ∧ ratio H X < peak H ∧ peak H < ratio H X + 1/H^2 := by
  have hp : 0 < H := by linarith
  have hm : 0 < H-1 := by linarith
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hv : 0 < X*H+1 := by positivity
  have h₁ : peak H - ratio H X = (H+1)*H/((H-1)*(X*H+1)) := by
    unfold peak ratio
    field_simp
    ring
  have h₂ : 0 < peak H - ratio H X := by rw [h₁]; positivity
  have h₃ : peak H - ratio H X < 1/H^2 := by
    rw [h₁]
    field_simp
    have h₄ := mul_le_mul_of_nonneg_right hx (show 0 ≤ H*(H-1) by positivity)
    have h₅ := mul_le_mul_of_nonneg_right hh (show 0 ≤ H^3 by positivity)
    nlinarith only [h₄,h₅,hh]
  have h₆ : 1 + 1/H^2 < peak H := by
    unfold peak
    field_simp
    nlinarith only [hh]
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem sep {H J X Z : ℚ} (hh : 2 ≤ H) (hx : 3*H^2 ≤ X)
    (hj : H+1 ≤ J) (hz : 3*J^2 ≤ Z) :
    ratio J Z < ratio H X ∧
    ratio H X - ratio J Z < 3*(J-H)/(H-1)^2 := by
  obtain ⟨_,h₁,h₂⟩ := approx hh hx
  obtain ⟨_,h₃,h₄⟩ := approx (by linarith : 2 ≤ J) hz
  have hp : 0 < H := by linarith
  have hq : 0 < J := by linarith
  have hm : 0 < H-1 := by linarith
  have hn : 0 < J-1 := by linarith
  have hd : 0 < J-H := by linarith
  have h₅ : peak J + 1/H^2 < peak H := by
    unfold peak
    field_simp
    have h₆ := mul_le_mul_of_nonneg_right hj (show 0 ≤ 2*H^2-(H-1) by nlinarith)
    nlinarith only [h₆,sq_nonneg H,hh]
  have h₆ : peak H - peak J ≤ 2*(J-H)/(H-1)^2 := by
    unfold peak
    field_simp
    nlinarith only [sq_nonneg (J-H)]
  have h₇ : 1/J^2 ≤ (J-H)/(H-1)^2 := by
    field_simp
    have h₈ := mul_le_mul_of_nonneg_right hj (sq_nonneg J)
    have h₉ := pow_le_pow_left₀ hm.le (by linarith : H-1 ≤ J) 2
    nlinarith only [h₈,h₉]
  rw [mul_div_assoc] at h₆ ⊢
  exact ⟨by linarith only [h₂,h₃,h₅], by linarith only [h₁,h₄,h₆,h₇]⟩

private theorem farey {s t : ℕ} {r q : ℚ} (ht : 0<t)
    (hq : 1 < q) (hr : q < r) (he : (s:ℚ)^6 * q = (t:ℚ)^6 * r) :
    6 < t*(r-q) := by
  have hq₀ : 0 < q := by linarith
  have ht₀ : 0 < (t:ℚ) := by exact_mod_cast ht
  have hs : t<s := by
    by_contra! hn
    have h₁ : (s:ℚ)^6 ≤ (t:ℚ)^6 := by exact_mod_cast Nat.pow_le_pow_left hn 6
    have h₂ := mul_le_mul_of_nonneg_right h₁ hq₀.le
    have h₃ := mul_lt_mul_of_pos_left hr (pow_pos ht₀ 6)
    linarith only [h₂,h₃,he]
  have hs₀ : (t:ℚ)+1 ≤ s := by exact_mod_cast hs
  have h₁ := pow_le_pow_left₀ (by positivity) hs₀ 6
  have h₂ : (t:ℚ)^6+6*t^5 ≤ (s:ℚ)^6 := by
    nlinarith only [h₁,pow_pos ht₀ 4,pow_pos ht₀ 3,pow_pos ht₀ 2,ht₀]
  have h₃ := mul_le_mul_of_nonneg_right h₂ hq₀.le
  have h₄ := mul_lt_mul_of_pos_left hq (pow_pos ht₀ 5)
  apply lt_of_mul_lt_mul_left _ (pow_pos ht₀ 5).le
  nlinarith only [h₃,h₄,he]

private theorem model {A B H X N C D : ℕ} (hh : 1 < H) (hX : 0 < X) (_hn : 0<N)
    (hu : N*((X-1)*H+1) = (H-1)*A*C^6)
    (hv : N*(X*H+1) = (H+1)*B*D^6) :
    (B:ℚ)*D^6*ratio H X=A*C^6 := by
  have hu₀ : (N:ℚ)*(((X-1:ℕ):ℚ)*H+1) = ((H-1:ℕ):ℚ)*A*C^6 := by exact_mod_cast hu
  have hv₀ : (N:ℚ)*(X*H+1) = (H+1)*B*D^6 := by exact_mod_cast hv
  rw [Nat.cast_sub (by omega : 1 ≤ X), Nat.cast_sub (by omega : 1 ≤ H), Nat.cast_one] at hu₀
  have hH : 1 < (H:ℚ) := by exact_mod_cast hh
  have hm : (0:ℚ) < H-1 := by linarith
  have hg : (0:ℚ) < X*H+1 := by positivity
  unfold ratio
  field_simp
  linear_combination -(((X:ℚ)-1)*H+1)*hv₀ + (X*H+1)*hu₀

/-- Two solutions with the same coefficient ratio and different multipliers
    cannot have both a small multiplier gap and a small mixed product. -/
theorem gap {A B H J X Z N M C D E F : ℕ} (hh : 1 < H) (hj : H<J)
    (hx : 3*H^2 ≤ X) (hz : 3*J^2 ≤ Z) (hn : 0<N) (hm : 0<M) (hb : 0<B)
    (hu : N*((X-1)*H+1) = (H-1)*A*C^6)
    (hv : N*(X*H+1) = (H+1)*B*D^6)
    (hs : M*((Z-1)*J+1) = (J-1)*A*E^6)
    (ht : M*(Z*J+1) = (J+1)*B*F^6) :
    2*(H-1)^2 < D*E*(J-H) := by
  have hX : 0<X := lt_of_lt_of_le (by positivity) hx
  have hp : 0<J := by omega
  have hZ : 0<Z := lt_of_lt_of_le (by positivity) hz
  have hh₀ : (2:ℚ) ≤ H := by exact_mod_cast hh
  have hj₀ : (H:ℚ)+1 ≤ J := by exact_mod_cast hj
  have hx₀ : 3*(H:ℚ)^2 ≤ X := by exact_mod_cast hx
  have hz₀ : 3*(J:ℚ)^2 ≤ Z := by exact_mod_cast hz
  have h₁ := model hh hX hn hu hv
  have h₂ := model (hh.trans hj) hZ hm hs ht
  have h₃ : ((↑(C*F:ℕ):ℚ)^6)*ratio J Z = ((↑(D*E:ℕ):ℚ)^6)*ratio H X := by
    apply mul_left_cancel₀ (show (B:ℚ) ≠ 0 by positivity)
    rw [Nat.cast_mul,Nat.cast_mul]
    linear_combination ((C:ℚ)^6)*h₂ - ((E:ℚ)^6)*h₁
  have hD : 0<D := by
    by_contra! hn'
    have hpos : 0 < N*(X*H+1) := by positivity
    rw [hv,show D=0 by omega] at hpos
    simp at hpos
  have hE : 0<E := by
    by_contra! hn'
    have hpos : 0 < M*((Z-1)*J+1) := by positivity
    rw [hs,show E=0 by omega] at hpos
    simp at hpos
  obtain ⟨h₄,h₅⟩ := sep hh₀ hx₀ hj₀ hz₀
  have h₆ := farey (Nat.mul_pos hD hE) (approx (by linarith : 2 ≤ (J:ℚ)) hz₀).1 h₄ h₃
  have h₇ := h₆.trans (mul_lt_mul_of_pos_left h₅ (by positivity))
  have h₈ : 0 < (H:ℚ)-1 := by linarith
  rw [Nat.cast_mul] at h₇
  field_simp at h₇
  have h₉ : 2*(((H-1:ℕ):ℚ))^2 < (D:ℚ)*E*((J-H:ℕ):ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ H), Nat.cast_sub hj.le, Nat.cast_one]
    nlinarith only [h₇]
  exact_mod_cast h₉

private theorem same {H X Z : ℚ} (hh : 2 ≤ H) (hx : 3*H^2 ≤ X) (hz : X < Z) :
    ratio H X < ratio H Z ∧ ratio H Z - ratio H X < 3/X := by
  have hp : 0 < H := by linarith
  have hm : 0 < H-1 := by linarith
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hZ : 0 < Z := hX.trans hz
  have hv : 0 < X*H+1 := by positivity
  have hv' : 0 < Z*H+1 := by positivity
  constructor
  · have ht : ratio H Z - ratio H X =
        (H+1)*H^2*(Z-X)/((H-1)*(X*H+1)*(Z*H+1)) := by
      unfold ratio
      field_simp
      ring
    rw [← sub_pos,ht]
    have : 0 < Z-X := by linarith
    positivity
  have h₁ := (approx hh (hx.trans hz.le)).2.1
  have h₂ : peak H - ratio H X < 3/X := by
    unfold peak ratio
    field_simp
    have ht := mul_le_mul_of_nonneg_right hh (show 0 ≤ X*H by positivity)
    nlinarith only [ht,hh]
  linarith only [h₁,h₂]

/-- With H fixed and arbitrary twists A, B, the next solution is
    at least quintic in X after adjusting for the twists. -/
theorem fixed_gap {A B H X Z N M C D E F : ℕ} (hh : 1 < H) (hx : 3*H^2 ≤ X) (hz : X<Z)
    (hn : 0<N) (hm : 0<M) (hb : 0<B) (ha : 0<A)
    (hu : N*((X-1)*H+1) = (H-1)*A*C^6)
    (hv : N*(X*H+1) = (H+1)*B*D^6)
    (hs : M*((Z-1)*H+1) = (H-1)*A*E^6)
    (ht : M*(Z*H+1) = (H+1)*B*F^6) :
    32*A*B*X^5 < N*M*Z := by
  have hX : 0<X := lt_of_lt_of_le (by positivity) hx
  have hZ : 0<Z := hX.trans hz
  have hh₀ : (2:ℚ) ≤ H := by exact_mod_cast hh
  have hz₀ : (X:ℚ) < Z := by exact_mod_cast hz
  have hx₀ : 3*(H:ℚ)^2 ≤ X := by exact_mod_cast hx
  have h₁ := model hh hX hn hu hv
  have h₂ := model hh hZ hm hs ht
  have h₃ : ((↑(D*E:ℕ):ℚ)^6)*ratio H X = ((↑(C*F:ℕ):ℚ)^6)*ratio H Z := by
    apply mul_left_cancel₀ (show (B:ℚ) ≠ 0 by positivity)
    rw [Nat.cast_mul,Nat.cast_mul]
    linear_combination ((E:ℚ)^6)*h₁ - ((C:ℚ)^6)*h₂
  have hC : 0<C := by
    by_contra! h
    have hpos : 0 < N*((X-1)*H+1) := by positivity
    rw [hu,show C=0 by omega] at hpos
    simp at hpos
  have hF : 0<F := by
    by_contra! h
    have hpos : 0 < M*(Z*H+1) := by positivity
    rw [ht,show F=0 by omega] at hpos
    simp at hpos
  obtain ⟨h₄,h₅⟩ := same hh₀ hx₀ hz₀
  have h₆ := farey (Nat.mul_pos hC hF) (approx hh₀ hx₀).1 h₄ h₃
  have h₇ := h₆.trans (mul_lt_mul_of_pos_left h₅ (by positivity))
  have h₈ : 2*X < C*F := by
    rw [Nat.cast_mul] at h₇
    field_simp at h₇
    exact_mod_cast (show 2*(X:ℚ) < C*F by linarith only [h₇])
  have h₉ : A*C^6 ≤ 2*N*X := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < H-1 by omega)
    rw [← mul_assoc,←hu]
    have hl : (X-1)*H+1 ≤ X*H := by
      have hxp := congrArg (fun i => i*H) (Nat.sub_add_cancel (show 1 ≤ X by omega))
      nlinarith only [hxp,hh]
    have hk := Nat.mul_le_mul_right (N*X) (show H ≤ 2*(H-1) by omega)
    nlinarith only [hk,Nat.mul_le_mul_left N hl]
  have h₁₀ : B*F^6 ≤ M*Z := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < H+1 by omega)
    rw [← mul_assoc,←ht]
    nlinarith only [Nat.le_mul_of_pos_right M hZ]
  have h₁₁ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h₈ (by decide : 6 ≠ 0))
    (Nat.mul_pos ha hb)
  apply Nat.lt_of_mul_lt_mul_left (a:=2*X)
  nlinarith only [h₁₁,Nat.mul_le_mul h₉ h₁₀]

end A211384Sixth
