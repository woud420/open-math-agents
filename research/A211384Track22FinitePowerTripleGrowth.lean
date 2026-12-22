import A211384Track22FinitePowerTerminal

/-!
# An unconditional exponent gain for three distinct primes in one band

There is no minimality or unit-step hypothesis. The gain holds
after multiplication by any positive integer x.
-/

namespace A211384Rounding.PowerLoss

variable {n p q t r s x y z k u v b e f g : ℕ}

theorem triple_gain (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hq : q.Prime) (ht : t.Prime)
    (hl : p < q) (hu : q < t) (hx : n = p*q*t*x)
    (hb : ExactFactors.weight r t < 2 * ExactFactors.weight r p) :
    excess r x < excess r n := by
  have hx₀ := Nat.pos_of_mul_pos_left (hx ▸ hn : 0 < p*q*t*x)
  have hi : n = p*q*(t*x) := by rw [← Nat.mul_assoc,← hx]
  have hj : n = p*t*(q*x) := by rw [← Nat.mul_assoc,Nat.mul_right_comm p t,← hx]
  have hq' : q*x ∣ n := ⟨p*t,by rw [Nat.mul_comm,← hj]⟩
  have ht' : t*x ∣ n := ⟨p*q,by rw [Nat.mul_comm,← hi]⟩
  have hdp := Nat.dvd_trans (Nat.dvd_mul_right p q) (show p*q ∣ n from ⟨_,hi⟩)
  have hdq := Nat.dvd_trans (Nat.dvd_mul_right ..) hq'
  have hdt := Nat.dvd_trans (Nat.dvd_mul_right ..) ht'
  have he := ExactFactors.weight_eq hr hs hdp
  have hf := ExactFactors.weight_eq hr hs hdq
  have hg := ExactFactors.weight_eq hr hs hdt
  have ha := strict_index hl
  have hb' := strict_index hu
  rw [he,hf] at ha
  rw [hf,hg] at hb'
  have h₁ := (Nat.pow_lt_pow_iff_right hr.one_lt).mp ha
  have h₂ := (Nat.pow_lt_pow_iff_right hr.one_lt).mp hb'
  by_contra! hd
  have hv : ∀ m, x ∣ m → m ∣ n → excess r n = excess r m := by
    intro m hm hm'
    have := excess_mono hn ho hr hs hm hm'
    have := excess_mono hn ho hr hs hm' (dvd_refl _)
    omega
  have h₃ := last_location (hi ▸ ho : ¬2 ∣ p*q*(t*x)) hr
    (hi ▸ hs : a (p*q*(t*x)) = r^s) hp hq hl (Nat.mul_pos ht.pos hx₀)
    he hf h₁ (by omega) (by rw [← hi];exact hv _ (Nat.dvd_mul_left ..) ht')
  have h₄ := last_location (hj ▸ ho : ¬2 ∣ p*t*(q*x)) hr
    (hj ▸ hs : a (p*t*(q*x)) = r^s) hp ht (hl.trans hu) (Nat.mul_pos hq.pos hx₀)
    he hg (by omega) hb (by rw [← hj];exact hv _ (Nat.dvd_mul_left ..) hq')
  rw [← hi] at h₃
  rw [← hj] at h₄
  have hp₃ := odd_factor ho hp hdp
  have h₅ := ExactFactors.distinct_offsets hp hp₃ hq ht hl hu hx₀
  have h₆ : q%(p-1)*(t*x) < n := by
    rw [hi]
    exact Nat.mul_lt_mul_of_pos_right ((pair_remainder hp hp₃ hq hl).2.1.trans_le
      (Nat.le_mul_of_pos_right _ hq.pos)) (Nat.mul_pos ht.pos hx₀)
  have h₇ : t%(p-1)*(q*x) < n := by
    rw [hj]
    exact Nat.mul_lt_mul_of_pos_right ((pair_remainder hp hp₃ ht (hl.trans hu)).2.1.trans_le
      (Nat.le_mul_of_pos_right _ ht.pos)) (Nat.mul_pos hq.pos hx₀)
  rcases lt_or_gt_of_ne h₅ with h₈|h₈
  · have := strict_index (Nat.sub_lt_sub_left h₆ h₈)
    omega
  have := strict_index (Nat.sub_lt_sub_left h₇ h₈)
  omega

theorem triple_divides (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hq : q.Prime) (ht : t.Prime)
    (hl : p < q) (hu : q < t) (hx : n = p*q*t*x)
    (hb : a t < a p^2) : r * (a p * a q * a t * a x) ∣ a n := by
  have hx₀ := Nat.pos_of_mul_pos_left (hx ▸ hn : 0 < p*q*t*x)
  have hh : p*q*t ∣ n := ⟨_,hx⟩
  have hpq := Nat.dvd_trans (Nat.dvd_mul_right ..) hh
  have hdp := Nat.dvd_trans (Nat.dvd_mul_right ..) hpq
  have hdq := Nat.dvd_trans (Nat.dvd_mul_left ..) hpq
  have hdt := Nat.dvd_trans (Nat.dvd_mul_left ..) hh
  have hdx := Nat.dvd_trans (Nat.dvd_mul_left ..) (dvd_of_eq hx.symm)
  have he := ExactFactors.weight_eq hr hs hdp
  have hf := ExactFactors.weight_eq hr hs hdq
  have hg := ExactFactors.weight_eq hr hs hdt
  have hz := ExactFactors.weight_eq hr hs hdx
  rw [he,hg,← pow_mul,Nat.mul_comm _ 2] at hb
  have hw := triple_gain hn ho hr hs hp hq ht hl hu hx
    ((Nat.pow_lt_pow_iff_right hr.one_lt).mp hb)
  have hm := mass_le hn ho hr hs hdx
  have hm' : mass r n = ExactFactors.weight r p + ExactFactors.weight r q +
      ExactFactors.weight r t + mass r x := by
    rw [hx,mass_mul r (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) ht.pos) hx₀,
      mass_mul r (Nat.mul_pos hp.pos hq.pos) ht.pos,mass_mul r hp.pos hq.pos,
      mass_prime _ hp,mass_prime _ hq,mass_prime _ ht]
  unfold excess at hw
  rw [he,hf,hg,hz,ExactFactors.weight_eq hr hs (dvd_refl n),
    ← pow_add,← pow_add,← pow_add,← pow_succ']
  exact Nat.pow_dvd_pow _ (by omega)

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.triple_divides
