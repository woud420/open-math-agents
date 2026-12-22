import A211384Track22FinitePowerQuotientComparison

/-!
# Two deletions for a short interval of indices

If p ≤ q < t, a prime-power term occurs at n = pqtx,
and c divides both q-1 and t-1, then c p ≥ t forces
one of pq or qt to lower excess. The cofactor x is arbitrary.
-/

namespace A211384Rounding.PowerLoss

variable {n p q t r s c x y : ℕ}

theorem end_exact (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hd : p*x ∣ n)
    (he : excess r n = excess r x) :
    excess r (p*x) = excess r x ∧ a (p*x) = a p*a x := by
  have h₁ := excess_mono hn ho hr hs (Nat.dvd_mul_left ..) hd
  have h₂ := excess_mono hn ho hr hs hd (dvd_refl _)
  exact ⟨by omega,last_equal hn ho hr hs hp hd (by omega)⟩

theorem short_choice (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hq : q.Prime) (ht : t.Prime)
    (hl : p ≤ q) (hu : q < t) (hx : n = p*q*t*x)
    (hc : c ∣ q-1) (hc' : c ∣ t-1) (hb : t ≤ c*p) :
    excess r (t*x) < excess r n ∨ excess r (p*x) < excess r n := by
  have hx₀ := Nat.pos_of_mul_pos_left (hx ▸ hn : 0 < p*q*t*x)
  have hi : q*(p*x) ∣ n := ⟨t,by rw [hx];ring⟩
  have hj : t*(p*x) ∣ n := ⟨q,by rw [hx];ring⟩
  have hk : p*(t*x) ∣ n := by rwa [Nat.mul_left_comm]
  have h₁ := Nat.dvd_trans (Nat.dvd_mul_left ..) hk
  have h₂ := Nat.dvd_trans (Nat.dvd_mul_left ..) hj
  by_contra! hf
  have ha := le_antisymm hf.1 (excess_mono hn ho hr hs h₁ (dvd_refl _))
  have hd := le_antisymm hf.2 (excess_mono hn ho hr hs h₂ (dvd_refl _))
  have he := end_exact hn ho hr hs hp hk ha
  have he' := end_exact hn ho hr hs hq hi hd
  have he'' := end_exact hn ho hr hs ht hj hd
  have h₃ := compare_last hn ho hr hs hq ht hu hi hj he'.1 he''.1 hc hc'
  have h₄ := lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono hl)) h₃
  have h₅ := Nat.mul_lt_mul_of_pos_right h₄ (positive (Nat.mul_pos hp.pos hx₀))
  rw [Nat.mul_comm (Q c (p*x)),Nat.mul_assoc,quot,← he''.2,Nat.mul_left_comm t,
    he.2] at h₅
  have h₆ := Nat.lt_of_mul_lt_mul_left h₅
  rw [← Nat.mul_assoc] at h₆
  exact h₆.not_ge (term_mono (Nat.mul_le_mul_right x hb))

theorem odd_minus_one (ho : ¬2 ∣ n) (hp : p.Prime) (hd : p ∣ n) :
    2 ∣ p-1 := by
  have := odd_factor ho hp hd
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨k,by omega⟩

theorem short_double (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hq : q.Prime) (ht : t.Prime)
    (hl : p ≤ q) (hu : q < t) (hx : n = p*q*t*x) (hb : t ≤ 2*p) :
    excess r (t*x) < excess r n ∨ excess r (p*x) < excess r n := by
  have hd := (show p*q*t ∣ n from ⟨_,hx⟩)
  have h₁ := Nat.dvd_trans (Nat.dvd_mul_right ..) hd
  exact short_choice hn ho hr hs hp hq ht hl hu hx
    (odd_minus_one ho hq (Nat.dvd_trans (Nat.dvd_mul_left ..) h₁))
    (odd_minus_one ho ht (Nat.dvd_trans (Nat.dvd_mul_left ..) hd)) hb

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.short_choice
#print axioms A211384Rounding.PowerLoss.short_double
