import A211384Track22FinitePowerProductTower

/-!
# An arithmetic obstruction to a small excess at a cube

Write X=a(p), J=a(p²)−a(p²−1), Q_p(p²)=X+h and
Q_p(p²−1)=X+d. At a unit step at p³,
(h+1)J ≡ 1 mod (X−1) and X divides dJ.
If d is positive and d(h−1)<X, these two conditions force
(h+1)J=X. In particular d is at least h+1.
-/

namespace A211384Rounding.PowerLoss

variable {X J d h B : ℕ}

theorem excess_residue (hx : 3 ≤ X) (hj : 2 ≤ J) (hl : J ≤ X)
    (hh : 0 < h) (hs : h+1 < X)
    (hc : (X+h)*J ≡ 1 [MOD X-1]) :
    ∃ B, 1 ≤ B ∧ B ≤ h ∧ (h+1)*J+B = B*X+1 := by
  have ht : (X+h) ≡ h+1 [MOD X-1] := by
    rw [show X+h = X-1+(h+1) by omega]
    simp [Nat.ModEq,Nat.add_mod]
  have hm := (ht.mul_right J).symm.trans hc
  have hn : J < X := by
    by_contra! H
    have h₁ : X ≡ 1 [MOD X-1] := by
      conv => lhs; rw [show X=X-1+1 by omega]
      simp [Nat.ModEq]
    rw [show J=X by omega] at hm
    have h₂ := (h₁.mul_left (h+1)).symm.trans hm
    rw [Nat.mul_one] at h₂
    unfold Nat.ModEq at h₂
    rw [Nat.mod_eq_of_lt (show 1 < X-1 by omega)] at h₂
    rcases (show h+1 ≤ X-1 by omega).eq_or_lt with hv|hv
    · rw [hv,Nat.mod_self] at h₂
      omega
    · rw [Nat.mod_eq_of_lt hv] at h₂
      omega
  have h₁ := Nat.le_mul_of_pos_left J (show 0<h+1 by omega)
  obtain ⟨B,hB⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ (h+1)*J by omega)).mp hm.symm
  have hw := Nat.mul_le_mul_left (h+1) (show J ≤ X-1 by omega)
  have hb : B < h+1 := Nat.lt_of_mul_lt_mul_left (by rw [Nat.mul_comm (X-1) (h+1)];omega :
    (X-1)*B < (X-1)*(h+1))
  have hb' : 0 < B := by
    by_contra! H
    rw [show B=0 by omega,Nat.mul_zero] at hB
    omega
  rw [Nat.mul_comm (X-1) B, Nat.mul_sub,Nat.mul_one] at hB
  refine ⟨B,hb',by omega,?_⟩
  have := Nat.le_mul_of_pos_right B (show 0 < X by omega)
  omega

theorem excess_small (hx : 3 ≤ X) (hj : 2 ≤ J) (hl : J ≤ X)
    (hh : 0 < h) (hs : h+1 < X) (hd : 0 < d) (he : d*(h-1)<X)
    (hc : (X+h)*J ≡ 1 [MOD X-1]) (ht : X ∣ d*J) :
    (h+1)*J = X ∧ h+1 ≤ d := by
  obtain ⟨B,hb,hb',hB⟩ := excess_residue hx hj hl hh hs hc
  have h₁ := congrArg (d*·) hB
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm d (h+1)] at h₁
  have h₂ : X ∣ d*(B-1) := by
    rw [Nat.mul_sub,Nat.mul_one,show d*B-d=d*(B*X)-(h+1)*(d*J) by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.dvd_mul_left _ _) _) (dvd_mul_of_dvd_right ht _)
  have h₃ := (Nat.mul_le_mul_left d (Nat.sub_le_sub_right hb' 1)).trans_lt he
  have h₄ : B = 1 := by
    by_contra! H
    exact (Nat.not_le_of_lt h₃) (Nat.le_of_dvd (Nat.mul_pos hd (by omega)) h₂)
  rw [h₄,Nat.one_mul] at hB
  refine ⟨by omega, Nat.le_of_mul_le_mul_right ?_ (show 0 < J by omega)⟩
  have := Nat.le_of_dvd (Nat.mul_pos hd (by omega)) ht
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.excess_small
