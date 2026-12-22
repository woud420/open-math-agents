import A211384Track22FinitePowerCubeWindow

/-!
# A threshold for the cyclotomic jump

When XS² ≤ gC the integer t cannot be below S.
Above S we have X S² D > g X S² + g² C.
The equality case t=S forces b to divide both
C−1 and XS−1 and fixes the entire width.
-/

namespace A211384Rounding.PowerLoss

variable {X C S Z u g D t b p v : ℕ}

theorem cube_high (hc : 1 ≤ C) (hu₀ : 0 < u) (hu : u ≤ S) (hz : g*C < X*Z)
    (hd : Z ∣ u*(C-1)) (he : b*Z+t = C*S) (hl : X*S^2 ≤ g*C) :
    S ≤ t := by
  by_contra! h
  have h₁ := (cube_remainders hc hd he).1
  have h₃ := Nat.le_of_dvd (Nat.mul_pos hu₀ (Nat.sub_pos_of_lt h)) h₁
  have h₄ := Nat.mul_le_mul hu (Nat.sub_le S t)
  have h₅ := Nat.mul_le_mul_left X (h₃.trans h₄)
  rw [sq S] at hl
  omega

theorem cube_price (hx : 1 < X) (hg : 1 < g) (hdiv : g ∣ X)
    (hb : 0 < b) (hc : 1 ≤ C) (hu : 0 < u) (hv : u ≤ S) (hz : g*C < X*Z)
    (hd : Z ∣ u*(C-1)) (he : b*Z+t = C*S) (ht : b*D+1 = X*t)
    (hl : X*S^2 ≤ g*C) : g < D := by
  exact lt_of_not_ge fun hm =>
    (cube_below hx hg hdiv hb hz he ht hm).not_ge (cube_high hc hu hv hz hd he hl)

theorem cube_growth (hx : 1 < X) (hg : 1 < g) (hdiv : g ∣ X)
    (hb : 0 < b) (hc : 1 ≤ C) (hu : 0 < u) (hv : u ≤ S) (hz : g*C < X*Z)
    (hd : Z ∣ u*(C-1)) (he : b*Z+t = C*S) (ht : b*D+1 = X*t)
    (hl : S < t) : g*(X*S^2+g*C) < X*S^2*D := by
  have h₁ := Nat.le_of_dvd (Nat.mul_pos hu (Nat.sub_pos_of_lt hl)) (cube_remainders hc hd he).2
  have h₂ := h₁.trans (Nat.mul_le_mul_right _ hv)
  rw [Nat.mul_sub] at h₂
  have h₃ : S*S+Z ≤ S*t := by
    have := Nat.mul_le_mul_left S hl.le
    omega
  have h₄ := Nat.mul_le_mul_left X h₃
  rw [Nat.mul_add] at h₄
  have h₅ : g*t ≤ S*D := by
    have h₆ := Nat.mul_lt_mul_of_pos_right (cube_ratio hb hz he)
      (show 0 < D from lt_trans (by omega : 0 < g)
        (lt_of_not_ge fun hm => (cube_below hx hg hdiv hb hz he ht hm).not_ge hl.le))
    rw [show b*g*D = g*(b*D) by ring,Nat.mul_assoc X] at h₆
    have h₇ := congrArg (g * ·) ht
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm g X] at h₇
    have h₈ : g ≤ X := Nat.le_of_dvd (by omega) hdiv
    by_contra! hn
    have h₉ := Nat.mul_le_mul_left X hn
    rw [Nat.mul_succ] at h₉
    omega
  calc
    _ < g*(X*(S*S)+X*Z) := Nat.mul_lt_mul_of_pos_left
      (by rw [sq];omega) (by omega)
    _ ≤ g*(X*(S*t)) := Nat.mul_le_mul_left _ h₄
    _ = X*S*(g*t) := by ring
    _ ≤ X*S*(S*D) := Nat.mul_le_mul_left _ h₅
    _ = _ := by ring

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_growth
