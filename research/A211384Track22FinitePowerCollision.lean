import A211384Track22FinitePowerEarlier

/-!
# Every third exponent exceeds twice the first

Two different primes q,t above p cannot put the lifted point
at the same distance from n. The fractional lengths are distinct
because (q mod (p-1))/q and (t mod (p-1))/t are reduced,
nonzero fractions with different prime denominators.
-/

namespace A211384Rounding.PowerLoss.ExactFactors

variable {n p q t r s e f g y u v i j k l : ℕ}

theorem distinct_offsets (hp : p.Prime) (hp₃ : 3 ≤ p) (hq : q.Prime) (ht : t.Prime)
    (hl : p < q) (hl' : q < t) (hy : 0 < y) :
    q%(p-1)*(t*y) ≠ t%(p-1)*(q*y) := by
  intro h
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at h
  have he := Nat.eq_of_mul_eq_mul_right hy h
  have hd : q ∣ q%(p-1)*t := by rw [he];exact Nat.dvd_mul_left ..
  obtain ⟨h₁,h₂,_⟩ := pair_remainder hp hp₃ hq hl
  rcases hq.dvd_mul.mp hd with hq'|hq'
  · exact Nat.not_dvd_of_pos_of_lt h₁ (by omega : q%(p-1) < q) hq'
  exact hl'.ne ((Nat.prime_dvd_prime_iff_eq hq ht).mp hq')

theorem distinct_quotients (h : ExactFactors n) (hn : ¬Earlier n)
    (hp : p.Prime) (hq : q.Prime) (ht : t.Prime) (hl : p < q) (hl' : q < t)
    (hd : p*q*t ∣ n) (hr : 1 < r) (hs : a n = r^s)
    (he : a p = r^e) (hf : a q = r^f) (hg : a t = r^g) :
    f/e ≠ g/e := by
  obtain ⟨y,hy⟩ := hd
  have hy₀ := Nat.pos_of_mul_pos_left (hy ▸ h.pos : 0 < p*q*t*y)
  have hq₁ : 1 < q*y := lt_of_lt_of_le hq.one_lt (Nat.le_mul_of_pos_right _ hy₀)
  have ht₁ : 1 < t*y := lt_of_lt_of_le ht.one_lt (Nat.le_mul_of_pos_right _ hy₀)
  have hi : n = p*q*(t*y) := by rw [← Nat.mul_assoc,← hy]
  have hi' : n = p*t*(q*y) := by rw [← Nat.mul_assoc,Nat.mul_right_comm p t,← hy]
  have hd₁ : p*q ∣ n := ⟨_,hi⟩
  have hd₂ : p*t ∣ n := ⟨_,hi'⟩
  have hl₁ : p*q < n := by
    rw [hi,Nat.mul_comm (p*q)]
    exact lt_index ht₁ (Nat.mul_pos hp.pos hq.pos)
  have hl₂ : p*t < n := by
    rw [hi',Nat.mul_comm (p*t)]
    exact lt_index hq₁ (Nat.mul_pos hp.pos ht.pos)
  have hu := h.location hp hq hl hi hr hs he hf
    (h.pair_incomparable hn hp hq hl.le hd₁ hl₁ he hf)
  have hv := h.location hp ht (hl.trans hl') hi' hr hs he hg
    (h.pair_incomparable hn hp ht (hl.trans hl').le hd₂ hl₂ he hg)
  intro h'
  exact distinct_offsets hp (h.large hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hd₁))
    hq ht hl hl' hy₀ ((Mark.unique hr hu hv).mpr (by rw [h']))

theorem triple (h : ExactFactors n) (hn : ¬Earlier n)
    (hp : p.Prime) (hq : q.Prime) (ht : t.Prime) (hl : p ≤ q) (hl' : q ≤ t)
    (hd : p*q*t ∣ n) (hr : 1 < r) (hs : a n = r^s)
    (he : a p = r^e) (hf : a q = r^f) (hg : a t = r^g) :
    2*e ≤ g := by
  have hn' := Nat.le_of_dvd h.pos hd
  have hl₁ : p*q < n := lt_of_lt_of_le
    (by rw [Nat.mul_comm (p*q)];exact lt_index ht.one_lt (Nat.mul_pos hp.pos hq.pos)) hn'
  have hl₂ : q*t < n := lt_of_lt_of_le
    (by rw [Nat.mul_assoc];exact lt_index hp.one_lt (Nat.mul_pos hq.pos ht.pos)) hn'
  have h₁ := h.pair_incomparable hn hp hq hl (Nat.dvd_trans
    (Nat.dvd_mul_right ..) hd) hl₁ he hf
  have h₂ := h.pair_incomparable hn hq ht hl' (Nat.dvd_trans
    (Nat.dvd_mul_left ..) (by rwa [Nat.mul_assoc] at hd : p*(q*t) ∣ n)) hl₂ hf hg
  have hlt : p < q := hl.lt_of_ne (fun ha => by subst q;exact h₁ (dvd_of_eq
    ((Nat.pow_right_inj hr).mp (he.symm.trans hf))))
  have hlt' : q < t := hl'.lt_of_ne (fun ha => by subst t;exact h₂ (dvd_of_eq
    ((Nat.pow_right_inj hr).mp (hf.symm.trans hg))))
  have h₃ := h.distinct_quotients hn hp hq ht hlt hlt' hd hr hs he hf hg
  have h₄ := strict_index hlt
  have h₅ := strict_index hlt'
  rw [he,hf] at h₄
  rw [hf,hg] at h₅
  have hef := (Nat.pow_lt_pow_iff_right hr).mp h₄
  have hfg := (Nat.pow_lt_pow_iff_right hr).mp h₅
  by_contra! hu
  exact h₃ ((Nat.div_eq_of_lt_le (by omega : 1*e ≤ f) (by omega)).trans
    (Nat.div_eq_of_lt_le (by omega : 1*e ≤ g) (by omega)).symm)

end A211384Rounding.PowerLoss.ExactFactors

#print axioms A211384Rounding.PowerLoss.ExactFactors.distinct_quotients
#print axioms A211384Rounding.PowerLoss.ExactFactors.triple
