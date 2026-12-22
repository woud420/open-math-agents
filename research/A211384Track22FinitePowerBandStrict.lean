import A211384Track22FinitePowerBandSharp

/-!
# Testing constancy without referring to either endpoint quotient

At d dividing p−1 the upper index d(p+1) is a multiple of p+1.
Consequently constancy implies that a(p+1) divides Q_d(p)(D−1),
D=a(p+1)−a(p). All the other d force strict jumps.
-/

namespace A211384Rounding.PowerLoss

variable {p m j d l i t : ℕ}

def anchor (p : ℕ) := a (p+1) / Nat.gcd (a (p+1)) (a p+1)

theorem FlatBand.anchor_dvd (b : FlatBand p 1 m j) :
    anchor p ∣ Q j p := by
  have h := divides (Nat.dvd_mul_left (p+1) j)
  rw [b.exact_formula.2] at h
  exact reduced_dvd (by omega) h

theorem FlatBand.anchor_bound (b : FlatBand p 1 m j)
    (hn : ¬ Earlier (p^2)) (hp : 26 ≤ p) :
    a (p+1) ≤ Q j p * (a (p+1)-(a p+1)) := by
  have h₀ := increases p
  have h₁ := orbit_even_pred (prime_iff.mpr b.prime) b.large
  have h₂ : ¬ Nat.Prime (p+1) := by
    intro hh
    rcases (Nat.dvd_prime hh).mp (show 2 ∣ p+1 by omega) with h|h <;> omega
  have h₃ : a p+1 < a (p+1) := by
    by_contra! h
    apply hn
    refine ⟨p+1,by nlinarith,by omega,h₂,by omega,by omega,?_⟩
    have hh : a (p+1) = a p+1 := by omega
    simpa only [Nat.add_sub_cancel,a_eq] using hh
  have h₄ := b.split
  have hj := Nat.pos_of_mul_pos_left (by omega : 0 < m*j)
  have hd := divides (Nat.dvd_mul_left (p+1) j)
  rw [b.exact_formula.2] at hd
  apply Nat.le_of_dvd (Nat.mul_pos (q_pos hj b.prime.pos) (Nat.sub_pos_of_lt h₃))
  rw [Nat.mul_sub]
  exact Nat.dvd_sub (Nat.dvd_mul_left ..) hd

theorem FlatBand.nonanchor (b : FlatBand p 1 m j) (he : l*d = j)
    (hn : ¬ anchor p ∣ Q d p) :
    ∃ t, BandWitness (m*l) (d*p) (d*(p+1)) t ∧
      Q m (j*p)*Q d p^2 < a t-a (t-1) := by
  rcases b.consequence he with h|h
  · exact (hn h.anchor_dvd).elim
  exact h

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.FlatBand.nonanchor
#print axioms A211384Rounding.PowerLoss.FlatBand.anchor_bound
