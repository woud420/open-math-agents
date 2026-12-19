import A211384Track22OffsetKBoth

/-!
# Keeping the three independent multipliers when d equals the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- Preserve all three multipliers in the construction at d=z. -/
theorem Prior.offset_witness (h : Prior (p*q*z)) (hz : 3≤z) (hk : 1<k)
    (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*(z*t)≤q)
    (hl : Q p (q*z)≤Q p z) :
    ∃ u w, 1<u ∧ ¬2∣u ∧ 1<w ∧ ¬2∣w ∧
      k*(u*(w*(t*z)))<p*q*z ∧ Q k (u*(w*(t*z)))*a z<a t := by
  obtain ⟨u,w,hu,ho,hw,hw',hp',hq',hn⟩ := offset_place (by omega : 1<z) hk
    (by omega : 1<z) ht hp hq
  have hb := Nat.lt_trans (by omega : 1<z) (lt_index hk (by omega : 0<z))
  have hv : 0<t := by omega
  have h₀ := Nat.mul_le_mul_right t (Nat.mul_le_mul_left 6 (by omega : 2≤k))
  have h₁ := Nat.mul_le_mul_right (z*t) (Nat.mul_le_mul_left 4 (by omega : 2≤k))
  have h₂ := Nat.le_mul_of_pos_left t (by omega : 0<z)
  have h₃ := Nat.le_mul_of_pos_right p (by omega : 0<z)
  have h₄ := Nat.le_mul_of_pos_right q (by omega : 0<z)
  have h₅ := Nat.lt_of_mul_lt_mul_right (by omega : 1*t<u*t)
  have h₆ := Nat.lt_of_mul_lt_mul_right (by omega : 1*(z*t)<w*(z*t))
  rw [Nat.mul_comm z t] at hn
  refine ⟨u,w,h₅,ho,h₆,hw',hn,?_⟩
  have h₇ := Nat.le_mul_of_pos_left (u*(w*(t*z))) (by omega : 0<k)
  have hi := h.product hu (Nat.mul_pos hw (by omega : 0<z)) (by omega : 1<t)
    (.inl ho) (by rw [Nat.mul_assoc w z t,Nat.mul_comm z t];omega)
  rw [Nat.mul_assoc w z t] at hi
  have ha := Nat.le_trans (Nat.mul_le_mul (term_mono hp') (term_mono hq')) hi
  rw [Nat.mul_comm z t] at ha
  have h₈ := Nat.mul_le_mul_left (Q k (u*(w*(t*z)))) ha
  rw [←Nat.mul_assoc _ _ (a t),quot] at h₈
  have h₉ := Nat.lt_of_le_of_lt h₈ (Nat.mul_lt_mul_of_pos_right
    (by have := gap (Nat.le_of_lt hn);omega : a (k*(u*(w*(t*z))))<a (p*q*z)) (positive hv))
  have h₁₀ := Nat.lt_of_lt_of_le h₉ (Nat.mul_le_mul_right _
    ((weak_value (by omega : 0<q) (by omega)).mp hl))
  have he : Q k (u*(w*(t*z)))*(a (p*z)*a (q*z))=Q k (u*(w*(t*z)))*a z*value p q z := by
    rw [value,←quot p z]
    ac_rfl
  rw [he,Nat.mul_comm (value ..)] at h₁₀
  exact Nat.lt_of_mul_lt_mul_right h₁₀

theorem offset_parity (ht : t=k*z+1) (hu : ¬2∣u) (hw : ¬2∣w) :
    ¬2∣k ∨ ¬2∣u*(w*t) := by
  by_cases h₂ : 2∣k
  · have := Nat.dvd_trans h₂ (Nat.dvd_mul_right k z)
    exact .inr (offset_not_even hu (offset_not_even hw (by omega)))
  exact .inl h₂

end A211384Rounding
#print axioms A211384Rounding.Prior.offset_witness
#print axioms A211384Rounding.offset_parity
