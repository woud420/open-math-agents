import A211384Track22FiniteSquareBinaryRecord

/-!
# The transfer to all higher quotients incurs no power loss

The same bound controls both primes at any passing peak, without
hypotheses on the number or the size of the factors of the base.
-/
namespace A211384Rounding

variable {p q z b c x y r d n : ℕ}

theorem Prior.binary_boundary (h : Prior n) (hp : 3≤p)
    (hl : p*x≤n) (hx : 4*binaryGridBox b≤x) : b<Q p x := by
  have hh := Nat.mul_le_mul_right x hp
  have ht := binaryGridBox_ge b
  obtain ⟨d,hd,hh',hr⟩ := h.binary_grid_record (by omega : 2*binaryGridBox b<n)
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<d) (by omega : 0<x)
  have hv := h.row (by decide : 0<2) hi hd (.inr ho) (by omega)
  have hu := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le hr hv)
    (positive (Nat.mul_pos hi (by omega : 0<d)))
  rw [quot] at hu
  apply Nat.lt_of_mul_lt_mul_right (a:=a x)
  rw [quot]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left b (term_mono h₁))
    (Nat.lt_of_lt_of_le hu (term_mono (by omega)))

theorem Peak.binary_odd (h : Peak p q z) (hp : 3≤p) :
    q*z<4*binaryGridBox (Q p z) := by
  apply Nat.lt_of_not_ge
  intro he
  exact Nat.not_le_of_lt (h.before.binary_boundary hp (by rw [Nat.mul_assoc]) he)
    (Nat.le_of_lt h.loss)

theorem Peak.binary_cap (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hr : packCeiling z≤r) : q<2*binaryGridBox r := by
  apply Nat.lt_of_not_ge
  intro he
  have hq := h.pair.right.large
  have ht := Nat.le_mul_of_pos_right (2*q) (by omega : 0<z)
  obtain ⟨d,hd,hh,hv⟩ := h.before.binary_grid_record (r:=r) (by omega)
  exact Nat.not_le_of_lt hv (Nat.le_trans (h.pack_ceiling hz hb hs hf hd (by omega)) hr)

theorem Peak.binary_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hr : packCeiling z≤r) (hq : 2*binaryGridBox r≤q) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent hz hc fun hf=>Nat.not_lt_of_ge hq (h.binary_cap hz (by omega) hs hf hr)

end A211384Rounding
#print axioms A211384Rounding.Prior.binary_boundary
#print axioms A211384Rounding.Peak.binary_odd
#print axioms A211384Rounding.Peak.binary_cap
#print axioms A211384Rounding.Peak.binary_descent
