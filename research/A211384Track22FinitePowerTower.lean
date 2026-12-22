import A211384Track22FinitePowerSquare

/-!
# Propagation through all intermediate powers

A precise value at a single power forces every earlier power,
and also the term immediately preceding each one.
-/

namespace A211384Rounding.PowerLoss

variable {x d i t k n g R : ℕ}

theorem cop_prev (hr : 1 < R) : R.Coprime (R-1) :=
  ((Nat.coprime_self_sub_left hr.le).mpr (Nat.coprime_one_left _)).symm

theorem consecutive_lower (hd : 1 < d) (hg : 0 < g) (hr : 1 < R)
    (ha : a d = g * R) (hb : a (d-1) = g * (R-1))
    (ht : a (d^k) ∣ g * R^t) (hi : 1 ≤ i) (hik : i ≤ k) :
    a (d^i) * R ≤ a (d^(i+1)) := by
  have h₁ := divides (Nat.pow_dvd_pow d hi)
  rw [pow_one,ha] at h₁
  obtain ⟨u,hu⟩ := Nat.dvd_trans (Nat.dvd_mul_right _ _) h₁
  have h₂ := Nat.dvd_trans (divides (Nat.pow_dvd_pow d hik)) ht
  rw [hu] at h₂
  have hc := ((cop_prev hr).pow_left t).of_dvd_left
    (Nat.dvd_of_mul_dvd_mul_left hg h₂)
  rw [pow_succ d]
  exact (lower hd (Nat.pow_pos (by omega)) hg hb hu hc).1

theorem tower_lower (hd : 1 < d) (hg : 0 < g) (hr : 1 < R)
    (ha : a d = g * R) (hb : a (d-1) = g * (R-1))
    (ht : a (d^k) ∣ g * R^t) (hi : 1 ≤ i) (hik : i ≤ k) :
    g * R^i ≤ a (d^i) := by
  induction i,hi using Nat.le_induction with
  | base => simp only [pow_one,ha,le_refl]
  | succ i hi ih =>
    rw [pow_succ R,← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (ih (by omega))).trans
      (consecutive_lower hd hg hr ha hb ht hi (by omega))

theorem tower_equal (hd : 1 < d) (hg : 0 < g) (hr : 1 < R)
    (ha : a d = g * R) (hb : a (d-1) = g * (R-1))
    (he : a (d^k) = g * R^k) (hi : 1 ≤ i) (hik : i ≤ k) :
    a (d^i) = g * R^i := by
  have ht : a (d^k) ∣ g * R^k := he ▸ Nat.dvd_refl _
  induction hik using Nat.decreasingInduction with
  | self => exact he
  | of_succ i hik ih =>
    have hu := consecutive_lower hd hg hr ha hb ht hi (Nat.le_of_succ_le hik)
    rw [ih (by omega),pow_succ R,← Nat.mul_assoc] at hu
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right hu (by omega))
      (tower_lower hd hg hr ha hb ht hi (by omega))

/-- A multiple of g(R-1) strictly between gR(T-1) and gRT is unique
when T is one modulo R-1. -/
theorem unique_prev (hr : 1 < R)
    (h : g * (R-1) ∣ x) (h₀ : g * (R-1) ∣ g * (R^(i+1)-1))
    (hl : g * R * (R^i-1) < x) (hu : x < g * R^(i+1)) :
    x = g * (R^(i+1)-1) := by
  have h₁ := Nat.le_mul_of_pos_right (g*R) (Nat.pow_pos (n:=i) (by omega : 0<R))
  rw [Nat.mul_sub,Nat.mul_one] at hl
  rw [pow_succ',← Nat.mul_assoc] at hu
  rw [Nat.mul_sub g (R^(i+1)),Nat.mul_one,pow_succ',← Nat.mul_assoc] at h₀ ⊢
  rcases lt_trichotomy x (g*R*R^i-g) with hlt|heq|hgt
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub h₀ h)
    rw [Nat.mul_sub,Nat.mul_one] at this
    omega
  · exact heq
  have h₂ : 2*g ≤ g*R := by
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ hr
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) (Nat.dvd_sub h h₀)
  rw [Nat.mul_sub,Nat.mul_one] at this
  omega

theorem tower_prev (hd : 1 < d) (hg : 0 < g) (hr : 1 < R)
    (ha : a d = g * R) (hb : a (d-1) = g * (R-1))
    (he : a (d^k) = g * R^k) (hi : 1 ≤ i) (hik : i ≤ k) :
    a (d^i-1) = g * (R^i-1) := by
  induction i,hi using Nat.le_induction with
  | base => simpa using hb
  | succ i hi ih =>
    have hid : 1 < d^i := one_lt_pow₀ hd (by omega)
    have hir : 1 < R^i := one_lt_pow₀ hr (by omega)
    have h₀ := tower_equal hd hg hr ha hb he (by omega : 1 ≤ i+1) hik
    have hc : R.Coprime (R^i-1) :=
      ((cop_prev hir).of_dvd_left (dvd_pow_self R (by omega)))
    have h₁ := (lower hid (by omega : 0 < d) hg (ih (by omega)) ha hc).2
      (by rw [← pow_succ',h₀,ha,pow_succ' R,Nat.mul_assoc])
    have hm : d < d*d^i := by
      simpa using Nat.mul_lt_mul_of_pos_left hid (show 0 < d by omega)
    have h₂ := strict_index (show d*(d^i-1) < d^(i+1)-1 by
      rw [pow_succ',Nat.mul_sub,Nat.mul_one]
      omega)
    rw [h₁,ha] at h₂
    have h₃ := strict_index (show d^(i+1)-1 < d^(i+1) by rw [pow_succ']; omega)
    rw [h₀] at h₃
    have hdv : d-1 ∣ d^(i+1)-1 := by
      simpa using Nat.pow_sub_one_dvd_pow_sub_one d (Nat.one_dvd (i+1))
    have hrv : R-1 ∣ R^(i+1)-1 := by
      simpa using Nat.pow_sub_one_dvd_pow_sub_one R (Nat.one_dvd (i+1))
    have h₄ := divides hdv
    rw [hb] at h₄
    exact unique_prev hr h₄ (Nat.mul_dvd_mul_left g hrv) h₂ h₃

theorem tower_jump (hd : 1 < d) (hg : 0 < g) (hr : 1 < R)
    (ha : a d = g * R) (hb : a (d-1) = g * (R-1))
    (he : a (d^k) = g * R^k) (hi : 1 ≤ i) (hik : i ≤ k) :
    a (d^i) = a (d^i-1) + g := by
  rw [tower_prev hd hg hr ha hb he hi hik,tower_equal hd hg hr ha hb he hi hik,
    Nat.mul_sub,Nat.mul_one]
  have := Nat.le_mul_of_pos_right g (Nat.pow_pos (n:=i) (by omega : 0<R))
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.tower_lower
#print axioms A211384Rounding.PowerLoss.tower_jump
