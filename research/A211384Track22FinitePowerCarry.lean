import A211384Track22FinitePowerAdvances

/-!
# Simultaneous exact remainders before the candidate

For n = y*p*q the increase over the last y*(q mod (p-1))
positions is a(y) times the corresponding increase at p*q.
The cofactor y may exceed q.
-/

namespace A211384Rounding.PowerLoss.ExactFactors

variable {n p q r s e f y u v : ℕ}

theorem edge (h : ExactFactors n) (hp : p.Prime) (hd : p*y ∣ n) :
    a ((p-1)*y) = a (p-1) * a y := by
  have hp' := Nat.dvd_trans (Nat.dvd_mul_right ..) hd
  have hy := Nat.dvd_trans (Nat.dvd_mul_left ..) hd
  exact prev_exact hp (h.large hp hp') (Nat.pos_of_dvd_of_pos hy h.pos)
    (prev_coprime h.unit hy (h.align p hp hp')) (h.mul _ _ hd)

theorem product_tail (h : ExactFactors n) (hp : p.Prime) (hq : q.Prime)
    (hl : p < q) (hd : p*q*y ∣ n) :
    a (p*q*y) = a (q*y*(p-1)) + a (q*y) ∧
    a (p*q*y) = a (p*y*(q-1)) + a (p*y) := by
  have hu : p*(q*y) ∣ n := by rwa [← Nat.mul_assoc]
  have hv : q*(p*y) ∣ n := by rwa [Nat.mul_left_comm]
  have hp₃ := h.large hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hu)
  constructor
  · rw [Nat.mul_assoc,h.mul _ _ hu,Nat.mul_comm (q*y),h.edge hp hu,
      prime_step (prime_iff.mpr hp) hp₃,Nat.add_mul,Nat.one_mul]
  rw [Nat.mul_assoc,Nat.mul_left_comm p q,h.mul _ _ hv,Nat.mul_comm (p*y),h.edge hq hv,
    prime_step (prime_iff.mpr hq) (by omega),Nat.add_mul,Nat.one_mul]

theorem lift_location (h : ExactFactors n) (hp : p.Prime) (hq : q.Prime)
    (hl : p < q) (hd : p*q*y ∣ n) (hr : 1 < r) (he : a p = r^e)
    (hf : a q = r^f) (hn : ¬e ∣ f) :
    a (p*q*y) = a (p*q*y - q%(p-1)*y) + r^(f%e)*a y := by
  have hdd := Nat.dvd_trans (Nat.dvd_mul_right ..) hd
  have hp' := Nat.dvd_trans (Nat.dvd_mul_right ..) hdd
  have hp₃ := h.large hp hp'
  have hy := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd h.pos)
  have hu := positive hy
  have hl' := Nat.le_mul_of_pos_right p hq.pos
  have ht := Nat.le_mul_of_pos_left q hp.pos
  have hw := positive (show 0 < p-1 by omega)
  have ha := prime_step (prime_iff.mpr hp) hp₃
  have hz := h.product_tail hp hq hl hd
  have hz' : a (p*q*y) = a (p*q)*a y := h.mul _ _ hd
  have hx : a (p*y) = a p*a y := h.mul _ _ (Nat.dvd_trans
    (Nat.mul_dvd_mul (Nat.dvd_mul_right ..) (dvd_refl _)) hd)
  obtain ⟨h₁,h₂,h₃⟩ := pair_remainder hp hp₃ hq hl
  have he' : 0 < e := by
    by_contra! h₀
    rw [show e = 0 by omega,pow_zero] at he
    omega
  obtain ⟨hv,hv',hv''⟩ := power_remainder (z:=p*q) hr he' hn
    (by rw [h.mul _ _ hdd,he,hf])
  rw [show r^e-1 = a (p-1) by omega] at hv' hv''
  have hj : a (p-1)*a y ∣ a (p*q*y - q%(p-1)*y) := by
    rw [← Nat.sub_mul,← h.edge hp (Nat.dvd_trans
      (Nat.mul_dvd_mul (Nat.dvd_mul_right ..) (dvd_refl _)) hd)]
    exact divides (Nat.mul_dvd_mul h₃ (dvd_refl _))
  have h₀ := strict_index (Nat.mul_lt_mul_of_pos_right
    (show p*(q-1) < p*q-q%(p-1) by rw [Nat.mul_sub,Nat.mul_one];omega) hy)
  rw [Nat.mul_right_comm p (q-1),Nat.sub_mul] at h₀
  have h₀' := strict_index (Nat.mul_lt_mul_of_pos_right
    (show p*q-q%(p-1) < p*q by omega) hy)
  rw [Nat.sub_mul] at h₀'
  have h₄ := hz.2
  have hv₀ := Nat.mul_pos hv hu
  have hv₁ := Nat.mul_lt_mul_of_pos_right hv' hu
  have h₆ : a y ∣ a (p*y*(q-1)) := divides
    (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..))
  have h₇ : a y ∣ a (p*q*y-q%(p-1)*y) := Nat.dvd_trans (Nat.dvd_mul_left ..) hj
  have h₈ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₀) (Nat.dvd_sub h₇ h₆)
  rw [hx,ha,Nat.add_mul,Nat.one_mul] at h₄
  have h₉ := Nat.mul_dvd_mul hv'' (dvd_refl (a y))
  rw [Nat.sub_mul,← hz'] at h₉
  let J := a (p*q*y-q%(p-1)*y)
  have h₁₀ : a (p-1)*a y ∣ J - (a (p*q*y) - r^(f%e)*a y) := Nat.dvd_sub hj h₉
  have h₁₁ : a (p-1)*a y ∣ a (p*q*y) - r^(f%e)*a y - J := Nat.dvd_sub h₉ hj
  change a (p*q*y) = J + r^(f%e)*a y
  change _ < J at h₀
  change J < _ at h₀'
  change a y ≤ J - _ at h₈
  rcases lt_trichotomy J (a (p*q*y)-r^(f%e)*a y) with ht'|ht'|ht'
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt ht') h₁₁
    omega
  · omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt ht') h₁₀
  omega

end A211384Rounding.PowerLoss.ExactFactors

#print axioms A211384Rounding.PowerLoss.ExactFactors.lift_location
