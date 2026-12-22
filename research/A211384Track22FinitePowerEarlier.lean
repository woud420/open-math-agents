import A211384Track22FinitePowerOrder

/-!
# Descent when an exponent divides another

For p ≤ q with pq a proper divisor, divisibility of a(q)-1
by a(p)-1 pins the increment at pq to one. This includes p=q.
-/

namespace A211384Rounding.PowerLoss.ExactFactors

variable {n p q r s e f y u v i j k l : ℕ}

theorem pair_descent (h : ExactFactors n) (hp : p.Prime) (hq : q.Prime)
    (hl : p ≤ q) (hd : p*q ∣ n) (ha : a (p-1) ∣ a (q-1)) :
    a (p*q) = a (p*q-1) + 1 := by
  have hp₃ := h.large hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hd)
  have hap := prime_step (prime_iff.mpr hp) hp₃
  have hq₃ := h.large hq (Nat.dvd_trans (Nat.dvd_mul_left ..) hd)
  have he := h.mul _ _ hd
  rcases hl.eq_or_lt with h'|h'
  · subst q
    rw [← sq]
    exact sq_jump (g:=1) (R:=a p) hp.one_lt (by decide) (lt_trans hp.one_lt (above hp.one_lt))
      (by rw [Nat.one_mul]) (by rw [Nat.one_mul,hap,Nat.add_sub_cancel])
      (by rw [Nat.one_mul,sq,sq,he])
  obtain ⟨hv,hv',hv''⟩ := pair_remainder hp hp₃ hq h'
  have hb := Nat.le_mul_of_pos_right p hq.pos
  have hi := strict_index (show (q-1)*p < p*q-q%(p-1) by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm q]
    omega)
  rw [h.edge hq (by rwa [Nat.mul_comm] : q*p ∣ n)] at hi
  have hk := Nat.le_of_dvd (Nat.sub_pos_of_lt hi) (Nat.dvd_sub (divides hv'')
    (Nat.dvd_trans ha (Nat.dvd_mul_right ..)))
  have hh := term_mono (show p*q-q%(p-1) ≤ p*q-1 by omega)
  have hh' := strict_index (show p*q-1 < p*q by omega)
  rw [prime_step (prime_iff.mpr hq) hq₃,Nat.mul_add,Nat.mul_one,Nat.mul_comm (a p)] at he
  omega

theorem pair_incomparable (h : ExactFactors n) (hn : ¬Earlier n)
    (hp : p.Prime) (hq : q.Prime) (hl : p ≤ q) (hd : p*q ∣ n) (ht : p*q < n)
    (he : a p = r^e) (hf : a q = r^f) : ¬e ∣ f := by
  intro hdiv
  have hp₃ := h.large hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hd)
  have hq₃ := h.large hq (Nat.dvd_trans (Nat.dvd_mul_left ..) hd)
  have ha := Nat.pow_sub_one_dvd_pow_sub_one r hdiv
  rw [← he,← hf,prime_step (prime_iff.mpr hp) hp₃,prime_step (prime_iff.mpr hq) hq₃,
    Nat.add_sub_cancel,Nat.add_sub_cancel] at ha
  have hj := h.pair_descent hp hq hl hd ha
  have h₁ := Nat.le_mul_of_pos_right p hq.pos
  have h₁₀ : p*q ≠ 10 := by
    intro h'
    exact h.odd (Nat.dvd_trans (by rw [h'];decide : 2 ∣ p*q) hd)
  have h₂₅ : p*q ≠ 25 := by
    intro h'
    have hd₅ : p ∣ 5 := hp.dvd_of_dvd_pow (n:=2)
      (by rw [show 5^2 = 25 by decide,← h'];exact Nat.dvd_mul_right ..)
    have hp₅ := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hd₅
    have hq₅ : q = 5 := by rw [hp₅] at h';omega
    rw [hp₅,hq₅] at hd
    exact (by decide +kernel : a (5*5) ≠ a 5*a 5) (h.mul _ _ hd)
  apply hn
  refine ⟨p*q,ht,by omega,Nat.not_prime_mul hp.ne_one hq.ne_one,h₁₀,h₂₅,?_⟩
  simpa only [a_eq] using hj

theorem exponent_dvd (h : ExactFactors n) (hp : p.Prime) (hd : p ∣ n)
    (hr : 1 < r) (hs : a n = r^s) (he : a p = r^e) : e ∣ s := by
  have hb := divides (h.align p hp hd)
  have hdv : r^e-1 ∣ r^s-1 := by
    rw [← he,← hs,prime_step (prime_iff.mpr hp) (h.large hp hd),h.unit,
      Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact hb
  have ht := Nat.gcd_eq_left hdv
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at ht
  have h₁ := Nat.one_le_pow e r (by omega)
  have h₂ := Nat.one_le_pow (Nat.gcd e s) r (by omega)
  exact Nat.gcd_eq_left_iff_dvd.mp ((Nat.pow_right_inj hr).mp (by omega))

end A211384Rounding.PowerLoss.ExactFactors

#print axioms A211384Rounding.PowerLoss.ExactFactors.pair_incomparable
#print axioms A211384Rounding.PowerLoss.ExactFactors.exponent_dvd
