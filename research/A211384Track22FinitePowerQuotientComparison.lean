import A211384Track22FinitePowerQuotientResidue

/-!
# Comparing two missing factors

If both p and q can be adjoined to x without increasing excess,
Q(c,x) divides the ratio a(q)/a(p) minus one whenever c divides
both p-1 and q-1. The same argument works for any index
whose term divides both predecessor terms.
-/

namespace A211384Rounding.PowerLoss

variable {n p q t r s c x y u v : ℕ}

theorem last_divides (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hd : p*x ∣ n)
    (he : excess r (p*x) = excess r x) (hc : c ∣ p-1) :
    Q c x ∣ a (p-1) := by
  have hp₃ := odd_factor ho hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hd)
  exact prev_quot hp hp₃ (Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd hn))
    (power_cop hp hp₃ hr hs hd) (last_equal hn ho hr hs hp hd he) hc

theorem compare_last (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hq : q.Prime) (hl : p < q)
    (hd : p*x ∣ n) (hd' : q*x ∣ n)
    (he : excess r (p*x) = excess r x) (he' : excess r (q*x) = excess r x)
    (hc : c ∣ p-1) (hc' : c ∣ q-1) :
    Q c x * a p < a q := by
  have hi := Nat.dvd_trans (Nat.dvd_mul_right ..) hd
  have hj := Nat.dvd_trans (Nat.dvd_mul_right ..) hd'
  obtain ⟨k,hk⟩ := ordered_dvd hr hs hi hj hl.le
  have h₁ := last_divides hn ho hr hs hp hd he hc
  have h₂ := last_divides hn ho hr hs hq hd' he' hc'
  have h₃ : 1 ≡ a p [MOD Q c x] := by
    rw [prime_step (prime_iff.mpr hp) (odd_factor ho hp hi)]
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [Nat.add_sub_cancel];exact h₁)
  have h₄ : 1 ≡ a q [MOD Q c x] := by
    rw [prime_step (prime_iff.mpr hq) (odd_factor ho hq hj)]
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [Nat.add_sub_cancel];exact h₂)
  have h₅ := ExactFactors.ratio hl hk h₃ h₄
  rw [hk,Nat.mul_comm (a p)]
  exact Nat.mul_lt_mul_of_pos_right h₅ (positive hp.pos)

theorem ratio_index (hn : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hq : q.Prime) (hl : p < q)
    (hd : p*x ∣ n) (hd' : q*x ∣ n)
    (he : excess r (p*x) = excess r x) (he' : excess r (q*x) = excess r x)
    (hc : c ∣ p-1) (hc' : c ∣ q-1)
    (hy : 0 < y) (hw : a x ≤ a p*a y) (hz : a (q*y) = a q*a y) :
    c*x < q*y := by
  have ha := compare_last hn ho hr hs hp hq hl hd hd' he he' hc hc'
  have hb := Nat.mul_le_mul_left (Q c x) hw
  rw [quot,← Nat.mul_assoc] at hb
  have hj := Nat.mul_lt_mul_of_pos_right ha (positive hy)
  rw [← hz] at hj
  exact lt_of_not_ge (fun ht => (lt_of_le_of_lt hb hj).not_ge (term_mono ht))

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.ratio_index
