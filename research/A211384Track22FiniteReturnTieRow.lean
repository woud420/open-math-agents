import A211384Track22FiniteReturnFirstTie

/-!
# Cost of increases at divisors of the odd neighbor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_tie_row (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^5≤q) (hj : a z≤4*a (z-1))
    (hi : i∣z-1) :
    Q 2 z≤Q 2 q ∧ Q 2 q≤Q 2 (q*i) ∧ Q 2 (q*i)<2*Q 2 z ∧
    Nat.gcd (Q 2 q) (Q z (q-1)) ∣ Q 2 (q*i)-Q 2 q ∧
    2*Q 2 (q*i)*a (z-1)<Q 2 z*a z := by
  obtain ⟨ho,hu,hl,_⟩ := h.return_tie_unit hz hb hs hf he hq hj
  have hq' := h.pair.right.large
  have hh := return_tie_propagate hq' (by omega) hu hi (by decide : 0<2)
  have hp := Nat.pos_of_dvd_of_pos hi (by omega : 0<z-1)
  have hn := Nat.le_of_dvd (by omega : 0<z-1) hi
  have h₁ : ¬2∣i := fun hd=> (by omega : ¬2∣z-1) (Nat.dvd_trans hd hi)
  have h₂ := h.before.scale twoPrime hq' hp (.inr h₁)
    (by rw [Nat.mul_comm i q,←Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega : 0<2*q))
  rw [Nat.mul_comm i q] at h₂
  obtain ⟨d,hd⟩ := hi
  have h₃ : ¬2∣d := fun hh=> (by omega : ¬2∣z-1)
    (by rw [hd];exact Nat.dvd_mul_left_of_dvd hh i)
  have h₄ : d*(q*i)=q*(z-1) := by rw [hd];ac_rfl
  have h₅ := h.pack_fan hz hb hs hf
    (Nat.lt_of_lt_of_le hq' (Nat.le_mul_of_pos_right q hp)) h₃
    (Nat.le_of_eq h₄.symm) (by rw [h₄];exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  rw [←quot] at h₅
  refine ⟨hl,h₂,?_,Nat.dvd_sub hh (Nat.gcd_dvd_left ..),h₅⟩
  have ht := Nat.lt_of_lt_of_le h₅ (Nat.mul_le_mul_left _ hj)
  rw [←Nat.mul_assoc] at ht
  have := Nat.lt_of_mul_lt_mul_right ht
  omega

theorem Peak.return_tie_inherit (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^5≤q) (hj : a z≤4*a (z-1))
    (hi : i∣z-1) :
    Q 2 (q*i)=Q 2 q ∨
      2*(Q 2 q+Nat.gcd (Q 2 q) (Q z (q-1)))*a (z-1)<Q 2 z*a z := by
  obtain ⟨_,hl,_,hd,ht⟩ := h.return_tie_row hz hb hs hf he hq hj hi
  by_cases hm : Q 2 (q*i)=Q 2 q
  · exact .inl hm
  right
  have hv := Nat.le_of_dvd (by omega) hd
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) ht

end A211384Rounding
#print axioms A211384Rounding.Peak.return_tie_row
#print axioms A211384Rounding.Peak.return_tie_inherit
