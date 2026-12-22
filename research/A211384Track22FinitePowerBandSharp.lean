import A211384Track22FinitePowerBandAmplify

/-!
# Sharpening the descent with the actual quotient at dp

Put C=Q_m(jp), k=Q_d(p), l d=j. A drop forces a jump
greater than C k². This avoids replacing k with its lower bound
a(d). Only the expression for the left endpoint is needed.
-/

namespace A211384Rounding.PowerLoss

variable {p m j d l i t : ℕ}

theorem FlatBand.scale_left (b : FlatBand p 1 m j) (he : l*d = j) :
    Q m (j*p) * Q l (d*p) * Q d p = a (p-1) := by
  have h := band_chain (m:=l) (l:=d) b.prime.pos
  rw [he] at h
  rw [Nat.mul_assoc,← h,← b.exact_formula.1]

theorem FlatBand.sharp (b : FlatBand p 1 m j) (he : l*d = j)
    (hw : BandWitness (m*l) (d*p) (d*(p+1)) t) :
    Q m (j*p)*Q d p^2 < a t-a (t-1) := by
  have hp := b.large
  have hx := b.split
  have hj := Nat.pos_of_mul_pos_left (by omega : 0 < m*j)
  have hm := Nat.pos_of_mul_pos_right (by omega : 0 < m*j)
  have hd := Nat.pos_of_mul_pos_left (by omega : 0 < l*d)
  have ht := hw.left
  have hr := hw.right
  have h₁ := term_mono (show d*p ≤ t-1 by omega)
  rw [← quot d p] at h₁
  obtain ⟨h₂,_,h₃⟩ := b.at_drop he hw
  have h₄ : Q l (d*(p+1)) < Q l (d*p) := by
    rcases eq_or_lt_of_le (show d*p ≤ t-1 by omega) with h|h
    · rwa [h]
    exact h₂.trans_le (b.lower_antitone he le_rfl h (by omega))
  have h₅ := (h₁.trans_lt h₃).trans_le (Nat.mul_le_mul_right _ h₄.le)
  have h₆ := Nat.mul_lt_mul_of_pos_left h₅
    (Nat.mul_pos (q_pos hm (Nat.mul_pos hj b.prime.pos)) (q_pos hd b.prime.pos))
  rw [show Q m (j*p)*Q d p*(Q d p*a p) = (Q m (j*p)*Q d p^2)*a p by ring,
    show Q m (j*p)*Q d p*(Q l (d*p)*(a t-a (t-1))) =
      (a t-a (t-1))*(Q m (j*p)*Q l (d*p)*Q d p) by ring,
    b.scale_left he] at h₆
  exact Nat.lt_of_mul_lt_mul_right (h₆.trans_le
    (Nat.mul_le_mul_left _ (term_mono (Nat.sub_le p 1))))

theorem FlatBand.consequence (b : FlatBand p 1 m j) (he : l*d = j) :
    FlatBand p 1 (m*l) d ∨
      ∃ t, BandWitness (m*l) (d*p) (d*(p+1)) t ∧
        Q m (j*p)*Q d p^2 < a t-a (t-1) := by
  by_cases ht : FlatBand p 1 (m*l) d
  · exact .inl ht
  have hp := b.large
  have h₀ : (m*l)*d = p-1 := by rw [Nat.mul_assoc,he,b.split]
  have hm := Nat.pos_of_mul_pos_right (by omega : 0 < m*l*d)
  have hd := Nat.pos_of_mul_pos_left (by omega : 0 < m*l*d)
  have hl := Nat.le_mul_of_pos_left p hd
  have hw : a (m*l*(d*(p+1))) ≤ a (m*l*(d*p))+a (d*p) := by
    rw [← Nat.mul_assoc (m*l),← Nat.mul_assoc (m*l),h₀]
    have := b.width
    have := term_mono (show p-1 ≤ d*p by omega)
    omega
  have hu := Nat.mul_lt_mul_of_pos_left (by omega : p < p+1) hd
  have hg := lt_of_le_of_ne (band_antitone hw le_rfl hu le_rfl)
    (fun h => ht ⟨b.toFinalBand,h₀,h⟩)
  obtain ⟨t,hw'⟩ := band_witness hm (by omega) hu hw hg
  exact .inr ⟨t,hw',b.sharp he hw'⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.FlatBand.consequence
