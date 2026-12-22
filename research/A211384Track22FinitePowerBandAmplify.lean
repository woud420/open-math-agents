import A211384Track22FinitePowerBandAnchors

/-!
# The first strict fall below a constant scale

Given a constant scale m at j, each d dividing j either also
has a constant scale or forces a jump exceeding Q_m(jp) a(d)².
-/

namespace A211384Rounding.PowerLoss

variable {p m j d l i t : ℕ}

theorem FlatBand.at_drop (b : FlatBand p 1 m j) (he : l*d = j)
    (hw : BandWitness (m*l) (d*p) (d*(p+1)) t) :
    Q l (d*(p+1)) < Q l (t-1) ∧ Q l t = Q l (d*(p+1)) ∧
      a (t-1) < Q l (d*(p+1)) * (a t-a (t-1)) := by
  have hp := b.large
  have hx := b.split
  have hj := Nat.pos_of_mul_pos_left (by omega : 0 < m*j)
  have hm := Nat.pos_of_mul_pos_right (by omega : 0 < m*j)
  have hl := Nat.pos_of_mul_pos_right (by omega : 0 < l*d)
  have h₁ := hw.left
  have h₂ := hw.right
  have ha := hw.fall
  have hb := hw.fixed t le_rfl h₂
  have hc := b.lower he (by omega : d*p ≤ d*(p+1)) le_rfl
  rw [hc,b.lower he (by omega : d*p ≤ t-1) (by omega)] at ha
  rw [hc,b.lower he h₁.le h₂] at hb
  have h₃ := Nat.lt_of_mul_lt_mul_left ha
  have h₄ := Nat.eq_of_mul_eq_mul_left (q_pos hm (Nat.mul_pos hj b.prime.pos)) hb
  exact ⟨h₃,h₄,band_cost hl (by omega) h₄ h₃⟩

theorem FlatBand.amplify (b : FlatBand p 1 m j) (he : l*d = j)
    (hw : BandWitness (m*l) (d*p) (d*(p+1)) t) :
    Q m (j*p)*a d^2 < a t-a (t-1) := by
  have hp := b.large
  have hx := b.split
  have hd : m*l*d = p-1 := by rw [Nat.mul_assoc,he,hx]
  have hh := hw.left
  have ha := (index_product_lower b.prime hp hd).trans (term_mono (by omega : d*p ≤ t-1))
  have hc := b.cap hd
  rw [b.lower he (Nat.mul_le_mul_left d (by omega : p ≤ p+1)) le_rfl,
    Nat.mul_one,Nat.mul_assoc] at hc
  have hd₀ := Nat.pos_of_mul_pos_left (by omega : 0 < m*l*d)
  have hj := Nat.pos_of_mul_pos_left (by omega : 0 < m*j)
  have hm := Nat.pos_of_mul_pos_right (by omega : 0 < m*j)
  have hi := ha.trans_lt (b.at_drop he hw).2.2
  have h₁ := Nat.mul_lt_mul_of_pos_left hi (Nat.mul_pos
    (q_pos hm (Nat.mul_pos hj b.prime.pos)) (positive hd₀))
  have h₂ := Nat.mul_le_mul_right (a t-a (t-1)) hc
  rw [show Q m (j*p)*a d*(Q l (d*(p+1))*(a t-a (t-1))) =
    Q m (j*p)*(Q l (d*(p+1))*a d)*(a t-a (t-1)) by ring] at h₁
  have h₃ := h₁.trans_le h₂
  have h₄ := strict_index (show p-1 < p by omega)
  apply Nat.lt_of_mul_lt_mul_left (a:=a (p-1))
  refine lt_of_le_of_lt ?_ h₃
  rw [sq,show Q m (j*p)*a d*(a d*a p) = a p*(Q m (j*p)*(a d*a d)) by ring]
  exact Nat.mul_le_mul_right _ h₄.le

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.FlatBand.amplify
