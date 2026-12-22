import A211384Track22FinitePowerBandLeft

/-!
# A restriction from the right-hand terms at all constant scales

For d dividing j use the term at d(p+1) twice. First remove
the part dividing X+1, then compare with the term at dp.
If the quotient Q_m is constant and a(d(p+1)) differs by
only a small amount from a(dp), this forces exact equality
or a lower bound for the first quotient at the scale j/d.
-/

namespace A211384Rounding.PowerLoss

variable {p m j d h t k v D : ℕ}

theorem FlatBand.remainder (b : FlatBand p 1 m j) (hd : d ∣ j)
    (he : Q j p = Q d p * v) :
    a (d*(p+1)) ∣ v*(a (d*(p+1))-Q d p*(a p+1)) ∧
    a (d*(p+1)) ∣ v*(Q d p*(a p+1)-a (d*(p+1))) := by
  have hh := (b.interior hd).2
  rw [he,Nat.mul_comm (Q d p),Nat.mul_assoc] at hh
  rw [Nat.mul_sub,Nat.mul_sub]
  exact ⟨Nat.dvd_sub (Nat.dvd_mul_left ..) hh,
    Nat.dvd_sub hh (Nat.dvd_mul_left ..)⟩

theorem FlatBand.small (b : FlatBand p 1 m j) (hd : d ∣ j) (hd₀ : 0 < d)
    (he : Q j p = Q d p * v) (hs : Q j p ≤ a (d*(p+1)))
    (hs' : v*(a (d*(p+1))-a (d*p)) ≤ a (d*(p+1))) :
    a (d*(p+1)) = Q d p*(a p+1) := by
  have h₁ := strict_index (Nat.mul_lt_mul_of_pos_left (by omega : p < p+1) hd₀)
  have hp := b.large
  have hb := b.split
  have hj := Nat.pos_of_mul_pos_left (by omega : 0 < m*j)
  have hv := Nat.pos_of_mul_pos_left (he ▸ q_pos hj b.prime.pos : 0 < Q d p*v)
  have h₀ := q_pos hd₀ b.prime.pos
  obtain ⟨h₂,h₃⟩ := b.remainder hd he
  rw [Nat.mul_add (Q d p),Nat.mul_one,quot] at h₂ h₃ ⊢
  rw [Nat.mul_comm] at he
  rcases lt_trichotomy (a (d*(p+1))) (a (d*p)+Q d p) with h|h|h
  · have ht := Nat.le_of_dvd (Nat.mul_pos hv (Nat.sub_pos_of_lt h)) h₃
    rw [Nat.mul_sub,Nat.mul_add v] at ht
    have := Nat.mul_lt_mul_of_pos_left h₁ hv
    omega
  · exact h
  have ht := Nat.le_of_dvd (Nat.mul_pos hv (Nat.sub_pos_of_lt h)) h₂
  rw [Nat.mul_sub,Nat.mul_add v] at ht
  rw [Nat.mul_sub] at hs'
  have := Nat.mul_pos hv h₀
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.FlatBand.small
