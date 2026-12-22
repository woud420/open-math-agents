import A211384Track22FinitePowerNinthEnd

/-!
# Large divisors entering a final block

Consider the block from (p-1)x to px. If a(y) divides a(px),
every multiple of y strictly inside costs at least a(y) at the
right endpoint. The left endpoint already costs a(p-1)a(x)
when the terms a(p-1) and a(x) are coprime.
-/

namespace A211384Rounding.PowerLoss

variable {p x n y r s j w b d k m t : ℕ}

theorem crossing_lower (hp : 1 < p) (hx : 0 < x)
    (hc : (a (p-1)).Coprime (a x)) :
    a (p-1) * a x ≤ a ((p-1)*x) := by
  exact Nat.le_of_dvd (positive (Nat.mul_pos (by omega) hx))
    (hc.mul_dvd_of_dvd_of_dvd (divides (Nat.dvd_mul_right ..))
      (divides (Nat.dvd_mul_left ..)))

theorem crossing_cost (hw : w < j) (hj : j < n)
    (hy : y ∣ j) (ht : a y ∣ a n) :
    a w + (j-w) + a y ≤ a n := by
  have h₀ := gap hw.le
  have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt (strict_index hj)) (Nat.dvd_sub ht (divides hy))
  have := strict_index hj
  omega

theorem crossing_many (hy : 0 < y) (ht : a y ∣ a n)
    (hj : y ∣ j) (hl : j < n) (hh : k*y ≤ j) :
    a (j-k*y) + (k+1)*a y ≤ a n := by
  induction k with
  | zero =>
    have := strict_index hl
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt (strict_index hl)) (Nat.dvd_sub ht (divides hj))
    simp only [Nat.zero_mul,Nat.sub_zero];omega
  | succ k ih =>
    rw [Nat.succ_mul k] at hh
    have h₀ := ih (by omega)
    have h₁ : y ∣ j-k*y := Nat.dvd_sub hj (Nat.dvd_mul_left ..)
    have h₂ : y ∣ j-(k+1)*y := Nat.dvd_sub hj (Nat.dvd_mul_left ..)
    have h₃ := strict_index (show j-(k+1)*y < j-k*y by rw [Nat.succ_mul k]; omega)
    have h₄ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₃) (Nat.dvd_sub (divides h₁) (divides h₂))
    rw [Nat.succ_mul (k+1)]
    omega

theorem crossing_row (hp : 1 < p) (hx : 0 < x) (hy : 0 < y)
    (hc : (a (p-1)).Coprime (a x)) (ht : a y ∣ a (p*x))
    (hj : 0 < (p*x)%y) (hk : (p*x)%y+k*y ≤ x) :
    a (p-1)*a x + (x-((p*x)%y+k*y)) + (k+1)*a y ≤ a (p*x) := by
  have h₀ := crossing_lower hp hx hc
  have h₁ := Nat.le_mul_of_pos_left x (show 0 < p by omega)
  have h₂ := crossing_many hy ht (Nat.dvd_sub_mod (p*x))
    (by omega : p*x-(p*x)%y < p*x) (by omega : k*y ≤ p*x-(p*x)%y)
  have h₃ : (p-1)*x = p*x-x := by rw [Nat.sub_mul, Nat.one_mul]
  have h₄ := gap (show (p-1)*x ≤ p*x-(p*x)%y-k*y by omega)
  omega

theorem crossing_excess (hp : p.Prime) (hp₃ : 3 ≤ p) (hx : 0 < x)
    (hc : (a (p-1)).Coprime (a x)) (ht : a y ∣ a (p*x))
    (hy : x < y) (hj : 0 < (p*x)%y) (hk : (p*x)%y ≤ x) :
    (a p+1) * a x ≤ a (p*x) := by
  have h₀ := crossing_row hp.one_lt hx (by omega) hc ht hj
    (show (p*x)%y+0*y ≤ x by simpa using hk)
  simp only [Nat.zero_mul,Nat.add_zero] at h₀
  have h₁ := strict_index hy
  have h₂ : a p * a x < a (p*x) := by
    rw [prime_step (prime_iff.mpr hp) hp₃,Nat.add_mul,Nat.one_mul]
    omega
  rw [← quot p x] at h₂ ⊢
  exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right h₂)

theorem crossing_in_power (hp : p.Prime) (hp₃ : 3 ≤ p) (hx : 0 < x)
    (hr : r.Prime) (hs : a n = r^s) (hd : p*x ∣ n) (hy : y ∣ n)
    (hxy : x < y) (hj : 0 < (p*x)%y) (hk : (p*x)%y ≤ x)
    (hyl : y ≤ p*x) : r * (a p * a x) ∣ a (p*x) := by
  have h₀ := ordered_dvd hr hs hy hd hyl
  have h₁ := divides hd
  have h₂ := Nat.dvd_trans (divides (Nat.dvd_mul_right ..)) h₁
  have h₃ := Nat.dvd_trans (divides (Nat.dvd_mul_left ..)) h₁
  rw [hs] at h₁ h₂ h₃
  have h₄ : r ∣ a p := by
    obtain ⟨k,_,hk'⟩ := (Nat.dvd_prime_pow hr).mp h₂
    have := above hp.one_lt
    rw [hk']
    exact dvd_pow_self _ (by intro e;rw [e,pow_zero] at hk';omega)
  have h₅ : (a p).Coprime (a (p-1)) := by
    rw [prime_step (prime_iff.mpr hp) hp₃]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hc := (((h₅.of_dvd_left h₄).pow_left s).of_dvd_left h₃).symm
  have h₆ := crossing_excess hp hp₃ hx hc h₀ hxy hj hk
  have h₇ : a p * a x < a (p*x) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (positive hx)) h₆
  exact prime_gain hr (by rw [pow_add r s s]; exact Nat.mul_dvd_mul h₂ h₃ :
    a p * a x ∣ r^(s+s)) h₁ h₇

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.crossing_row
#print axioms A211384Rounding.PowerLoss.crossing_in_power
