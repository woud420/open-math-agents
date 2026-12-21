import A211384Track22FiniteReturnBillFull

/-!
# Strict additive improvements for each of the two previous quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem ReturnTerms.paid_gaps (h : ReturnTerms p q z) (hc : Crossing p q z)
    (hh : k*a z≤Q p (z-1)*a (z-1)) (hk : 0<k) :
    k+Q p z<Q p (z-1) ∧ 2*k+2*Q p (q*z)<Q p (z-1) := by
  obtain ⟨hm,ht⟩ := h.rate hc hh hk
  have ha := Nat.mul_le_mul_left (Q p (z-1)-Q p z)
    (Nat.le_of_lt (Nat.lt_trans hc.drop (h.left hc)))
  have hv := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hm ha)
  have he := Nat.mul_le_mul_left (Q p (z-1)-2*Q p (q*z)) (h.left hc).le
  rw [←Nat.mul_assoc] at ht
  have hd := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le ht he)
  omega

theorem ReturnTerms.gap_at (h : ReturnTerms p q z) (hc : Crossing p q z) (hp : p≤z) :
    Q (p-1) z+Q p z<Q p (z-1) ∧ 2*Q (p-1) z+2*Q p (q*z)<Q p (z-1) :=
  h.paid_gaps hc (by
    rw [quot,quot]
    exact term_mono (by rw [Nat.sub_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one];omega))
    (q_pos (by have := hc.hp;omega) (by have := hc.hz;omega))

theorem ReturnTerms.binary_gaps (h : ReturnTerms 2 q z) (hc : Crossing 2 q z) :
    Q 2 z+1<Q 2 (z-1) ∧ 2*Q 2 (q*z)+2<Q 2 (z-1) := by
  have hz := hc.hz
  obtain ⟨hh,ht⟩ := h.gap_at hc (by omega)
  have := q_pos (by decide : 0<2-1) (by omega : 0<z)
  omega

theorem ReturnTerms.odd_gaps (h : ReturnTerms p q z) (hc : Crossing p q z)
    (hp : 3≤p) (hz : 3≤z) :
    Q (p/2) z+Q p z<Q p (z-1) ∧
    2*Q (p/2) z+2*Q p (q*z)<Q p (z-1) := by
  have hh : Q (p/2) z*a z≤Q p (z-1)*a (z-1) := by
    rw [quot,quot]
    apply term_mono
    calc
      _ ≤ p/2*(2*(z-1)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (by omega)
  exact h.paid_gaps hc hh (q_pos (by omega) (by omega))

end A211384Rounding
#print axioms A211384Rounding.ReturnTerms.paid_gaps
#print axioms A211384Rounding.ReturnTerms.gap_at
#print axioms A211384Rounding.ReturnTerms.binary_gaps
#print axioms A211384Rounding.ReturnTerms.odd_gaps
