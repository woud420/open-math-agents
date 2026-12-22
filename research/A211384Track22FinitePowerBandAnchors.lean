import A211384Track22FinitePowerBandRight

/-!
# Cancellation through an intermediate constant scale

Write j=ld and m j=p-1. If Q_m is constant on [jp,j(p+1)]
then the quotient Q_l on [dp,d(p+1)] is nonincreasing.
Its drop is multiplied by the full Q_m in the final interval.
-/

namespace A211384Rounding.PowerLoss

variable {p m j d l i r s : ℕ}

theorem band_chain (hi : 0 < i) :
    Q (m*l) i = Q m (l*i)*Q l i := by
  apply Nat.eq_of_mul_eq_mul_right (positive hi)
  rw [quot,Nat.mul_assoc,Nat.mul_assoc,quot,quot]

theorem FlatBand.lower (b : FlatBand p 1 m j) (he : l*d = j)
    (hi : d*p ≤ i) (hu : i ≤ d*(p+1)) :
    Q (m*l) i = Q m (j*p) * Q l i := by
  have hp := b.large
  have hx := b.split
  have hd := Nat.pos_of_mul_pos_left (by
    rw [he];exact Nat.pos_of_mul_pos_left (by omega : 0 < m*j) : 0 < l*d)
  have h₁ := Nat.mul_le_mul_left l hi
  have h₂ := Nat.mul_le_mul_left l hu
  rw [← Nat.mul_assoc,he] at h₁
  rw [← Nat.mul_assoc l d,he] at h₂
  rw [band_chain ((Nat.mul_pos hd b.prime.pos).trans_le hi),b.fixed h₁ h₂]

theorem FlatBand.lower_fixed_iff (b : FlatBand p 1 m j) (he : l*d = j) :
    FlatBand p 1 (m*l) d ↔ Q l (d*(p+1)) = Q l (d*p) := by
  have hp := b.large
  have hx := b.split
  have hj := Nat.pos_of_mul_pos_left (by omega : 0 < m*j)
  have hm := Nat.pos_of_mul_pos_right (by omega : 0 < m*j)
  have hi := Nat.mul_le_mul_left d (by omega : p ≤ p+1)
  have h₁ := b.lower he hi le_rfl
  have h₂ := b.lower he le_rfl hi
  constructor
  · intro hh
    have h := hh.equal
    rw [h₁,h₂] at h
    exact Nat.eq_of_mul_eq_mul_left (q_pos hm (Nat.mul_pos hj b.prime.pos)) h
  · intro hh
    exact ⟨b.toFinalBand,by rw [Nat.mul_assoc,he,hx],by rw [h₁,h₂,hh]⟩

theorem FlatBand.lower_antitone (b : FlatBand p 1 m j) (he : l*d = j)
    (hi : d*p ≤ r) (hrs : r < s) (hu : s ≤ d*(p+1)) :
    Q l s ≤ Q l r := by
  have hp := b.large
  have hx := b.split
  have hj := Nat.pos_of_mul_pos_left (by omega : 0 < m*j)
  have hm := Nat.pos_of_mul_pos_right (by omega : 0 < m*j)
  have h₀ : (m*l)*d = p-1 := by rw [Nat.mul_assoc,he,hx]
  have hd := Nat.pos_of_mul_pos_left (by omega : 0 < m*l*d)
  have hw : a (m*l*(d*(p+1))) ≤ a (m*l*(d*p))+a (d*p) := by
    rw [← Nat.mul_assoc (m*l),← Nat.mul_assoc (m*l),h₀]
    have h₁ := b.width
    have h₂ := Nat.le_mul_of_pos_left p hd
    have h₃ := term_mono (show p-1 ≤ d*p by omega)
    omega
  have h := band_antitone hw hi hrs hu
  rw [b.lower he (by omega) hu,b.lower he hi (by omega)] at h
  exact Nat.le_of_mul_le_mul_left h (q_pos hm (Nat.mul_pos hj b.prime.pos))

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.FlatBand.lower_antitone
