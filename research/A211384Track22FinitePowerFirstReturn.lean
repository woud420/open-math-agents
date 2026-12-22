import A211384Track22FinitePowerShortPrimesList

/-!
# First return to exact multiplication

At a prime term X=a(p), all a(i), 0<i<p, are coprime to X.
Consequently a(ip)/(a(i) X) is an integer. If the ratio at
three exceeds one but later equals one, its first return
requires a strict doubling and a greedy multiplier of one.
-/

namespace A211384Rounding.PowerLoss

variable {p i j d k r s : ℕ}

def scaleRatio (p i : ℕ) := Q i p / a i

theorem scale_divides (hp : (a p).Prime) (hi : 0 < i) (hl : i < p) :
    a i ∣ Q i p :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (positive hi) (strict_index hl))).symm.dvd_of_dvd_mul_right
      (by rw [quot];exact divides (Nat.dvd_mul_right ..))

theorem scale_eq (hp : (a p).Prime) (hi : 0 < i) (hl : i < p) :
    scaleRatio p i * a i = Q i p :=
  Nat.div_mul_cancel (scale_divides hp hi hl)

theorem scale_pos (hp : (a p).Prime) (hi : 0 < i) (hl : i < p) :
    0 < scaleRatio p i :=
  Nat.pos_of_mul_pos_right (by rw [scale_eq hp hi hl];exact q_pos hi (by omega) :
    0 < scaleRatio p i * a i)

theorem ratio_trans (hp : (a p).Prime) (hi : 0 < i) (hl : i < p)
    (hd : d ∣ i) : scaleRatio p d * a d ∣ scaleRatio p i * a i := by
  have hd₀ := Nat.pos_of_dvd_of_pos hd hi
  have hdi := Nat.le_of_dvd hi hd
  rw [scale_eq hp hi hl,scale_eq hp hd₀ (by omega)]
  apply Nat.dvd_of_mul_dvd_mul_right (positive (show 0 < p by omega))
  rw [quot,quot]
  exact divides (Nat.mul_dvd_mul hd (dvd_refl _))

theorem ratio_grow (hp : (a p).Prime) (hj : 0 < j) (hl : j < p)
    (hi : 0 < i) (ht : i < j) : scaleRatio p i*a i < scaleRatio p j*a j := by
  rw [scale_eq hp hj hl,scale_eq hp hi (by omega)]
  have h := strict_index (Nat.mul_lt_mul_of_pos_right ht (by omega : 0 < p))
  rw [← quot,← quot j p] at h
  exact Nat.lt_of_mul_lt_mul_right h

theorem reset_modulus (hj : 3 ≤ j) (hg : 2*a (j-1) < a j) :
    a j = modulus j := by
  have hh := step_le hj
  obtain ⟨b,hb⟩ := modulus_dvd hj
  have hh' : b < 2 := by
    by_contra! he
    have := Nat.mul_le_mul_left (modulus j) he
    omega
  have := positive (show 0 < j by omega)
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · rw [Nat.mul_zero] at hb;omega
  simpa using hb

structure FirstReturn (p j : ℕ) : Prop where
  prime : (a p).Prime
  large : 4 ≤ j
  below : j < p
  exact : scaleRatio p j = 1
  prior : ∀ i, 3 ≤ i → i < j → 1 < scaleRatio p i

theorem FirstReturn.rise (h : FirstReturn p j) : 2*a (j-1) < a j := by
  have := h.large
  have ha := ratio_grow h.prime (by omega) h.below (by omega : 0 < j-1) (by omega)
  rw [h.exact,Nat.one_mul] at ha
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (h.prior _ (by omega) (by omega))) ha

theorem FirstReturn.full (h : FirstReturn p j) : a j = modulus j :=
  reset_modulus (by have := h.large;omega) h.rise

theorem FirstReturn.support (h : FirstReturn p j) (hd : d ∣ j) :
    scaleRatio p d * a d ∣ a j := by
  have hh := ratio_trans h.prime (by have := h.large;omega) h.below hd
  rwa [h.exact,Nat.one_mul] at hh

theorem first_return (hp : (a p).Prime) (ht : 1 < scaleRatio p 3)
    (hi : 3 ≤ i) (hl : i < p) (he : scaleRatio p i = 1) :
    ∃ j, FirstReturn p j ∧ j ≤ i := by
  have hh : ∃ j, 3 ≤ j ∧ scaleRatio p j = 1 := ⟨i,hi,he⟩
  let j := Nat.find hh
  have hj : 3 ≤ j ∧ scaleRatio p j = 1 := Nat.find_spec hh
  have hu : j ≤ i := Nat.find_min' hh ⟨hi,he⟩
  have h₂ : j ≠ 3 := by intro h;rw [h] at hj;omega
  refine ⟨j,⟨hp,by omega,by omega,hj.2,?_⟩,hu⟩
  intro k hk hkj
  have hh' := scale_pos hp (show 0 < k by omega) (by omega)
  have hn : scaleRatio p k ≠ 1 := fun he' => Nat.find_min hh hkj ⟨hk,he'⟩
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.FirstReturn.full
#print axioms A211384Rounding.PowerLoss.first_return
