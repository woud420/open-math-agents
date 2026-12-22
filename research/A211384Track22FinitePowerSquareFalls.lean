import A211384Track22FinitePowerSquareBand

/-!
# Simultaneous falls for every even complementary divisor

Use only the narrow width and the two endpoint products.
No hypothesis on the increase at the divided indices is needed.
-/

namespace A211384Rounding.PowerLoss

variable {p m j h : ℕ}

theorem FinalBand.falls (b : FinalBand p h)
    (hf : ¬ endDouble p ∣ h+1) (hd : 2 ∣ m) (he : m*j = p-1) :
    ∃ t, BandWitness m (j*p) (j*(p+1)) t := by
  have hp := b.large
  have hj : 0 < j := Nat.pos_of_mul_pos_left (by omega : 0 < m*j)
  have h₁ := Nat.le_mul_of_pos_left p hj
  have hl : m*(j*p) = (p-1)*p := by rw [← Nat.mul_assoc,he]
  have hr : m*(j*(p+1)) = (p-1)*(p+1) := by rw [← Nat.mul_assoc,he]
  have hw := b.width
  have ha := term_mono (show p-1 ≤ j*p by omega)
  exact band_all (Nat.mul_pos (by omega) b.prime.pos)
    (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) (by decide : 0 < 2)
    (b.missing hf) hd hl hr (by omega) (by omega)

theorem exact_end_falls (hp : p.Prime) (hp₃ : 3 ≤ p)
    (hs : a (p^2) = a p^2) (hf : 2 < endDouble p)
    (hd : 2 ∣ m) (he : m*j = p-1) :
    ∃ t, BandWitness m (j*p) (j*(p+1)) t :=
  (exact_band hp hp₃ hs).falls (Nat.not_dvd_of_pos_of_lt (by decide) hf) hd he

theorem index_product_lower (hp : p.Prime) (hp₃ : 3 ≤ p)
    (he : m*j = p-1) : a j*a p ≤ a (j*p) := by
  have hd := divides (show j ∣ p-1 from ⟨m,by rw [Nat.mul_comm,he]⟩)
  have hh : (a (p-1)).Coprime (a p) := by
    rw [prime_step (prime_iff.mpr hp) hp₃,Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hj := Nat.pos_of_mul_pos_left (by omega : 0 < m*j)
  exact Nat.le_of_dvd (positive (Nat.mul_pos hj hp.pos))
    ((hh.of_dvd_left hd).mul_dvd_of_dvd_of_dvd
      (divides (Nat.dvd_mul_right ..)) (divides (Nat.dvd_mul_left ..)))

theorem FinalBand.cap (b : FinalBand p h) (he : m*j = p-1) :
    Q m (j*(p+1))*a j ≤ a (p-1)*h := by
  have hp := b.large
  have hj := Nat.pos_of_mul_pos_left (by omega : 0 < m*j)
  have h₁ := index_product_lower b.prime hp he
  have h₂ := strict_index (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self p) hj)
  have h₃ := Nat.mul_le_mul_left (Q m (j*(p+1))) (h₁.trans h₂.le)
  rw [quot,← Nat.mul_assoc m,he,b.right,Nat.mul_add (a (p-1)),Nat.mul_one] at h₃
  have h₄ := prime_step (prime_iff.mpr b.prime) hp
  by_contra! hh
  have h₅ := Nat.mul_le_mul_right (a p)
    (show a (p-1)*h+1 ≤ Q m (j*(p+1))*a j from hh)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm (a (p-1)),
    Nat.mul_assoc,Nat.mul_assoc] at h₅
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.FinalBand.falls
#print axioms A211384Rounding.PowerLoss.FinalBand.cap
