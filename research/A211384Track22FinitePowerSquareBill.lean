import A211384Track22FinitePowerSquareFalls

/-!
# An increment exceeding a(j) squared at each selected divisor

For every factorization mj=p-1 with m even, the missing common
factor forces a term in (jp,j(p+1)] whose actual increment D has
hD > a(j)^2. At an exact square this always gives a composite
witness. The intervals for different j are disjoint.
-/

namespace A211384Rounding.PowerLoss

variable {p m j h t i : ℕ}

theorem FinalBand.large_jump (b : FinalBand p h)
    (he : m*j = p-1) (hw : BandWitness m (j*p) (j*(p+1)) t) :
    a j^2 < h*(a t-a (t-1)) := by
  have hp := b.large
  have hj := Nat.pos_of_mul_pos_left (by omega : 0 < m*j)
  have hy := positive (by omega : 0 < p-1)
  have h₁ := hw.left
  have h₂ := (index_product_lower b.prime hp he).trans
    (term_mono (by omega : j*p ≤ t-1))
  have h₃ := (Nat.mul_lt_mul_of_pos_left (h₂.trans_lt hw.cost) (positive hj))
  rw [← Nat.mul_assoc,← sq,← Nat.mul_assoc (a j),Nat.mul_comm (a j)
    (Q m (j*(p+1)))] at h₃
  have h₄ := h₃.trans_le (Nat.mul_le_mul_right _ (b.cap he))
  have ha := strict_index (show p-1 < p by omega)
  apply Nat.lt_of_mul_lt_mul_left (a:=a (p-1))
  rw [Nat.mul_comm _ (a j^2),← Nat.mul_assoc]
  exact (Nat.mul_le_mul_left (a j^2) ha.le).trans_lt h₄

theorem exact_bill (hp : p.Prime) (hp₃ : 3 ≤ p)
    (hs : a (p^2) = a p^2) (hf : 2 < endDouble p)
    (hd : 2 ∣ m) (he : m*j = p-1) :
    ∃ t, j*p < t ∧ t ≤ j*(p+1) ∧ ¬ t.Prime ∧
      a j^2 < a t-a (t-1) ∧ a t ≤ Q m (j*(p+1))*modulus t := by
  obtain ⟨t,hw⟩ := exact_end_falls hp hp₃ hs hf hd he
  have h₁ := (exact_band hp hp₃ hs).large_jump he hw
  rw [Nat.one_mul] at h₁
  have hj := Nat.pos_of_mul_pos_left (by omega : 0 < m*j)
  have ht := hw.left
  have hh := Nat.le_mul_of_pos_left p hj
  have hx := Nat.one_le_pow 2 (a j) (positive hj)
  refine ⟨t,ht,hw.right,?_,h₁,hw.cap⟩
  intro h
  rw [prime_step (prime_iff.mpr h) (by omega),Nat.add_sub_cancel_left] at h₁
  omega

theorem interval_separated (hi : i < j) (hj : j ≤ p) :
    i*(p+1) < j*p := by
  have hh := Nat.mul_le_mul_right p (show i+1 ≤ j from hi)
  rw [Nat.add_mul,Nat.one_mul] at hh
  rw [Nat.mul_add,Nat.mul_one]
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.exact_bill
#print axioms A211384Rounding.PowerLoss.interval_separated
