import A211384Track22FinitePowerShort

/-!
# A cubic remainder at the ninth power

For 1<g<X and 1≤y≤g write h=(g-y)X+y, B=gX³-h. If E g³=X,
then B cannot divide E h³-1. A putative quotient z would give
1 < E y³ + z y < X while this sum is one modulo X.
-/

namespace A211384Rounding.PowerLoss

variable {X g y h E B z : ℕ}

theorem digit_square (hg : g < X) (hy : y < g)
    (hh : h = (g-y)*X + y) :
    h^2 ≤ g * (g-y) * X^2 := by
  let d := g-y
  have hd : 1 ≤ d := by unfold d;omega
  have h₀ : y+2 ≤ X := by omega
  have h₁ : 2*X+y ≤ X^2 := by nlinarith
  have h₂ := Nat.mul_le_mul_left d h₁
  have h₃ := Nat.le_mul_of_pos_left y hd
  have h₄ : 2*d*X+y ≤ d*X^2 := by nlinarith
  have h₅ := Nat.mul_le_mul_left y h₄
  change h = d*X+y at hh
  change h^2 ≤ g*d*X^2
  rw [hh,show g=d+y by unfold d;omega]
  nlinarith only [h₅]

theorem digit_quotient (hg : g < X) (hy : y < g) (hy₀ : 0 < y)
    (hh : h = (g-y)*X + y) (hb : B + h = g * X^3)
    (hz : E * h^3 = z*B + 1) :
    z < E * (g * (g-y)) := by
  have hx : 2 ≤ X := by omega
  have h₁ : h < g*X := by
    have h₀ := Nat.mul_le_mul_right y hx
    rw [Nat.mul_comm X y] at h₀
    rw [Nat.sub_mul] at hh
    have := Nat.mul_le_mul_right X hy.le
    omega
  have h₂ := Nat.mul_le_mul_left (X^2) (show h+1 ≤ g*X by omega)
  rw [Nat.mul_add,Nat.mul_one, Nat.mul_left_comm (X^2) g,← pow_succ,show 2+1=3 by decide] at h₂
  have h₃ : h < X^2 := h₁.trans_le (by rw [sq];exact Nat.mul_le_mul_right X hg.le)
  have h₄ : X^2*h < B := by omega
  have h₅ := Nat.mul_le_mul_right h (digit_square hg hy hh)
  rw [← pow_succ, Nat.mul_assoc (g * (g-y))] at h₅
  have h₆ := Nat.mul_le_mul_left E (h₅.trans (Nat.mul_le_mul_left _ h₄.le))
  rw [← Nat.mul_assoc E,hz] at h₆
  exact Nat.lt_of_mul_lt_mul_right (show z*B < E*(g*(g-y))*B by omega)

theorem digit_sum (hy : y ≤ g) (hz : z < E * (g * (g-y))) (hy₀ : 0 < y) :
    E * y^3 + z*y < E * g^3 := by
  have h₀ := Nat.mul_lt_mul_of_pos_right hz hy₀
  have h₁ : y^3 + g*(g-y)*y ≤ g^3 := by
    let d := g-y
    change y^3+g*d*y ≤ g^3
    rw [show g=d+y by unfold d;omega]
    nlinarith [Nat.zero_le (d^3), Nat.zero_le (d^2*y), Nat.zero_le (d*y^2)]
  have h₂ := Nat.mul_le_mul_left E h₁
  rw [Nat.mul_add,← Nat.mul_assoc E (g*(g-y))] at h₂
  omega

theorem ninth_arith (hg : 1 < g) (hg' : g < X) (hy₀ : 0 < y) (hy : y ≤ g)
    (hh : h = (g-y)*X+y) (hb : B+h = g * X^3) (he : E*g^3=X)
    (hz : E*h^3=z*B+1) : False := by
  have he₀ := Nat.pos_of_mul_pos_right (show 0 < E*g^3 by omega)
  have h₁ : 1 < h := by
    rcases eq_or_lt_of_le hy with h|h
    · rw [h,Nat.sub_self,Nat.zero_mul,Nat.zero_add] at hh
      omega
    have := Nat.le_mul_of_pos_left X (Nat.sub_pos_of_lt h)
    omega
  have hz₀ : 0 < z := by
    have := one_lt_pow₀ h₁ (by decide : 3 ≠ 0)
    have := Nat.le_mul_of_pos_left (h^3) he₀
    by_contra! h
    rw [show z=0 by omega,Nat.zero_mul] at hz
    omega
  have h₂ : y < g := by
    by_contra! hl
    rw [show y=g by omega,Nat.sub_self,Nat.zero_mul,Nat.zero_add] at hh
    have hd : g ∣ B := (Nat.dvd_add_iff_left (show g ∣ h by rw [hh])).mpr
      (show g ∣ B+h by rw [hb];exact Nat.dvd_mul_right ..)
    have hd' : g ∣ E*h^3 := by
      rw [hh]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
    rw [hz] at hd'
    have := Nat.dvd_one.mp ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hd z)).mpr hd')
    omega
  have h₃ := digit_quotient hg' h₂ hy₀ hh hb hz
  have h₄ := digit_sum hy h₃ hy₀
  rw [he] at h₄
  have h₅ : y ≡ h [MOD X] := by
    rw [hh]
    exact (Nat.modEq_iff_dvd' (Nat.le_add_left ..)).mpr
      (by rw [Nat.add_sub_cancel];exact Nat.dvd_mul_left ..)
  have h₆ := ((h₅.pow 3).mul_left E).add (h₅.mul_left z)
  rw [hz,Nat.add_right_comm,←Nat.mul_add,hb] at h₆
  have h₇ : 1 ≡ z*(g*X^3)+1 [MOD X] :=
    (Nat.modEq_iff_dvd' (Nat.le_add_left ..)).mpr (by
      rw [Nat.add_sub_cancel]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) _)
  have h₈ := (h₆.trans h₇.symm).eq_of_lt_of_lt h₄ (by omega)
  have := Nat.mul_pos hz₀ hy₀
  have := Nat.mul_pos he₀ (Nat.pow_pos (n:=3) hy₀)
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.ninth_arith
