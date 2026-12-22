import A211384Track22FinitePowerSquareBill

/-!
# Both endpoint identities when there is no large increment

A small-increment interval forces a fixed multiplier at every
point and recovers both endpoint values from the same divisor k
of a(p−1). This applies also when the final doubling quotient is two.
-/

namespace A211384Rounding.PowerLoss

variable {p m j h t i : ℕ}

structure FlatBand (p h m j : ℕ) : Prop extends FinalBand p h where
  split : m*j = p-1
  equal : Q m (j*(p+1)) = Q m (j*p)

theorem FinalBand.flat (b : FinalBand p h) (he : m*j = p-1)
    (hs : ∀ t, j*p < t → t ≤ j*(p+1) → h*(a t-a (t-1)) ≤ a j^2) :
    FlatBand p h m j := by
  have hp := b.large
  have hm := Nat.pos_of_mul_pos_right (by omega : 0 < m*j)
  have hj := Nat.pos_of_mul_pos_left (by omega : 0 < m*j)
  have hl := Nat.le_mul_of_pos_left p hj
  have h₁ := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self p) hj
  have hw : a (m*(j*(p+1))) ≤ a (m*(j*p))+a (j*p) := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc m,he]
    have := term_mono (by omega : p-1 ≤ j*p)
    have := b.width
    omega
  refine ⟨b,he,le_antisymm (band_antitone hw le_rfl h₁ le_rfl) ?_⟩
  by_contra! hh
  obtain ⟨t,ht⟩ := band_witness hm (by omega) h₁ hw hh
  exact (b.large_jump he ht).not_ge (hs t ht.left ht.right)

theorem FlatBand.fixed (b : FlatBand p h m j) (hi : j*p ≤ i) (hu : i ≤ j*(p+1)) :
    Q m i = Q m (j*p) := by
  have hp := b.large
  have he := b.split
  have hj := Nat.pos_of_mul_pos_left (by omega : 0 < m*j)
  have hl := Nat.le_mul_of_pos_left p hj
  have hw : a (m*(j*(p+1))) ≤ a (m*(j*p))+a (j*p) := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc m,he]
    have := term_mono (by omega : p-1 ≤ j*p)
    have := b.width
    omega
  rcases hi.eq_or_lt with rfl|h₁
  · rfl
  rcases hu.eq_or_lt with rfl|h₂
  · exact b.equal
  exact le_antisymm (band_antitone hw le_rfl h₁ hu)
    (b.equal.ge.trans (band_antitone hw hi h₂ le_rfl))

theorem FlatBand.formula (b : FlatBand p h m j) :
    ∃ k, 0 < k ∧ a (p-1) = Q m (j*p)*k ∧
      a (j*p) = k*(a p*h) ∧ a (j*(p+1)) = k*(a p*h+1) := by
  have hp := b.large
  have he := b.split
  have hj := Nat.pos_of_mul_pos_left (by omega : 0 < m*j)
  have hm := Nat.pos_of_mul_pos_right (by omega : 0 < m*j)
  have hu := q_pos hm (Nat.mul_pos hj b.prime.pos)
  have h₁ := b.width
  rw [← he, Nat.mul_assoc, Nat.mul_assoc m,← quot m,← quot m,b.equal,
    ← Nat.mul_sub,he] at h₁
  obtain ⟨k,hk⟩ := (show Q m (j*p) ∣ a (p-1) from ⟨_,h₁.symm⟩)
  have hv := positive (by omega : 0 < p-1)
  refine ⟨k,Nat.pos_of_mul_pos_left (by omega : 0 < Q m (j*p)*k),hk,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left hu
    rw [quot,← Nat.mul_assoc m,he,b.left,hk,Nat.mul_assoc]
  · apply Nat.eq_of_mul_eq_mul_left hu
    rw [← b.equal,quot,← Nat.mul_assoc m,he,b.right,hk,b.equal,Nat.mul_assoc]

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.FinalBand.flat
#print axioms A211384Rounding.PowerLoss.FlatBand.formula
