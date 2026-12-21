import A211384Track22FiniteReturnTrace

/-!
# Each strict rise above q is paid by its own denominator
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_trace_edge (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (ho : 2∣z) (hi : i∣z-1) :
    Q 2 q≤Q 2 (q*i) ∧ returnTrace q i ∣ Q 2 (q*i)-Q 2 q ∧
    2*Q 2 (q*i)*a (z-1)<Q 2 z*a z := by
  have hq' := h.pair.right.large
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
  exact ⟨h₂,Nat.dvd_sub (return_trace_dvd hq' hp) (residual_dvd ..),h₅⟩

theorem Peak.return_trace_pair (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^161≤q^41)
    (hi : i∣z-1) :
    Q 2 (q*i)=Q 2 q ∨
      2*(Q 2 z*tieGap q z+returnTrace q i)*a (z-1)<Q 2 z*a z := by
  obtain ⟨ho,_,h₀,_⟩ := h.return_tie_band hz hb hs hf he hq
  obtain ⟨hl,hd,ht⟩ := h.return_trace_edge hz hb hs hf ho hi
  by_cases hm : Q 2 (q*i)=Q 2 q
  · exact .inl hm
  right
  have hv := Nat.le_of_dvd (by omega) hd
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) ht

end A211384Rounding
#print axioms A211384Rounding.Peak.return_trace_edge
#print axioms A211384Rounding.Peak.return_trace_pair
