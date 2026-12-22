import A211384Track22FinitePowerBandFlat

/-!
# A common divisor retained at constant scales

Let d divide j, mj=p−1. If the quotient at scale m stays
constant, both a(dp)/(a(p)h) after cancellation and
a(d(p+1))/(a(p)h+1) after cancellation divide the same k.
In particular a(j) divides k. At h=1 we can identify k
with Q_j(p).
-/

namespace A211384Rounding.PowerLoss

variable {p m j h t i d : ℕ}

def retained (p h d : ℕ) :=
  Nat.lcm (a (d*p) / Nat.gcd (a (d*p)) (a p*h))
    (a (d*(p+1)) / Nat.gcd (a (d*(p+1))) (a p*h+1))

theorem FlatBand.retain (b : FlatBand p h m j) (hd : d ∣ j) :
    Q m (j*p) * Nat.lcm (a j) (retained p h d) ∣ a (p-1) := by
  obtain ⟨k,hk,hy,hu,hv⟩ := b.formula
  have h₁ := divides (Nat.mul_dvd_mul hd (dvd_refl p))
  have h₂ := divides (Nat.mul_dvd_mul hd (dvd_refl (p+1)))
  rw [hu] at h₁
  rw [hv] at h₂
  have hp := b.large
  have he := b.split
  have hj := Nat.pos_of_mul_pos_left (by omega : 0 < m*j)
  have hh := positive (Nat.mul_pos hj b.prime.pos)
  rw [hu] at hh
  have h₃ := divides (Nat.dvd_mul_right j p)
  have h₄ := divides (Nat.dvd_mul_right j (p+1))
  rw [hu] at h₃
  rw [hv,Nat.mul_add,Nat.mul_one] at h₄
  rw [hy]
  exact Nat.mul_dvd_mul_left _ (Nat.lcm_dvd ((Nat.dvd_add_right h₃).mp h₄)
    (Nat.lcm_dvd (reduced_dvd (Nat.pos_of_mul_pos_left hh) h₁)
       (reduced_dvd (Nat.succ_pos _) h₂)))

theorem FlatBand.exact_formula (b : FlatBand p 1 m j) :
    a (p-1) = Q m (j*p)*Q j p ∧ a (j*(p+1)) = Q j p*(a p+1) := by
  obtain ⟨k,_,hy,hu,hv⟩ := b.formula
  rw [Nat.mul_one,← quot] at hu
  rw [Nat.mul_one] at hv
  rw [Nat.eq_of_mul_eq_mul_right (positive b.prime.pos) hu]
  exact ⟨hy,hv⟩

theorem FlatBand.interior (b : FlatBand p 1 m j) (hd : d ∣ j) :
    Q d p ∣ Q j p ∧ a (d*(p+1)) ∣ Q j p*(a p+1) := by
  have hh := divides (Nat.mul_dvd_mul hd (dvd_refl p))
  rw [← quot,← quot j] at hh
  rw [← b.exact_formula.2]
  exact ⟨Nat.dvd_of_mul_dvd_mul_right (positive b.prime.pos) hh,
    divides (Nat.mul_dvd_mul hd (dvd_refl _))⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.FlatBand.retain
#print axioms A211384Rounding.PowerLoss.FlatBand.interior
