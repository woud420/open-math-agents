import A211384Track22OffsetK

/-!
# Transferring an arbitrary earlier quotient to the offset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem offset_not_even (hu : ¬2∣u) (hw : ¬2∣w) : ¬2∣u*w :=
  fun hd => hw ((twoPrime.coprime_of_not_dvd hu).dvd_of_dvd_mul_left hd)

/-- Compare any earlier d-row with a rectangle at t=kz+1. -/
theorem Prior.offset_ratio (h : Prior (p*q*z)) (hz : 1<z) (hk : 1<k)
    (hd : 1<d) (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*(d*t)≤q) :
    Q k d*(a (p*z)*a (q*z)) < a (p*q*z)*a t := by
  obtain ⟨u,w,hu,ho,wpos,hw,hp',hq',hn⟩ := offset_place hz hk hd ht hp hq
  have hb := Nat.lt_trans hz (lt_index hk (by omega : 0<z))
  have hv : 0<t := by omega
  have he := Nat.le_mul_of_pos_left (u*(w*(d*t))) (by omega : 0<k)
  have he₁ := h.product hu (Nat.mul_pos wpos (by omega : 0<d)) (by omega : 1<t)
    (.inl ho) (by rw [Nat.mul_assoc w d t];omega)
  rw [Nat.mul_assoc w d t] at he₁
  have ha := Nat.le_trans (Nat.mul_le_mul (term_mono hp') (term_mono hq')) he₁
  have hm : ¬2∣k ∨ ¬2∣u*(w*t) := by
    by_cases h₂ : 2∣k
    · have := Nat.dvd_trans h₂ (Nat.dvd_mul_right k z)
      exact .inr (offset_not_even ho (offset_not_even hw (by omega)))
    exact .inl h₂
  have he₂ : u*(w*t)*d=u*(w*(d*t)) := by ac_rfl
  have hi := h.row (by omega : 0<k) (Nat.mul_pos hu (Nat.mul_pos wpos hv)) hd hm
    (by rw [he₂];exact hn)
  rw [he₂] at hi
  have hs := Nat.mul_le_mul hi ha
  rw [←Nat.mul_assoc _ _ (a t),quot] at hs
  exact Nat.lt_of_le_of_lt hs (Nat.mul_lt_mul_of_pos_right
    (by have := gap (Nat.le_of_lt hn);omega) (positive hv))

theorem Prior.offset_upper (h : Prior (p*q*z)) (hz : 1<z) (hk : 1<k)
    (hd : 1<d) (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*(d*t)≤q)
    (hl : Q p (q*z)≤Q p z) : Q k d*a z<a t := by
  have hh := h.offset_ratio hz hk hd ht hp hq
  have h₁ := Nat.mul_pos (by omega : 0<d) (by have := lt_index hk (by omega : 0<z);omega : 0<t)
  have h₂ := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide : 0<4)
    (by omega : 0<k)) h₁) hq
  have hv := (weak_value h₂ (by omega)).mp hl
  have h₃ := Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_right _ hv)
  have he : Q k d*(a (p*z)*a (q*z))=Q k d*a z*value p q z := by
    rw [value,←quot p z]
    ac_rfl
  rw [he,Nat.mul_comm (value ..)] at h₃
  exact Nat.lt_of_mul_lt_mul_right h₃

theorem Prior.offset_jump (h : Prior (p*q*z)) (hz : 1<z) (hk : 1<k)
    (hd : 1<d) (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*(d*t)≤q)
    (hl : Q p (q*z)≤Q p z) (hv : Q k z+b≤Q k d) :
    a (k*z)+b*a z<a t ∧ b*a z<modulus t := by
  have hh := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hv)
    (h.offset_upper hz hk hd ht hp hq hl)
  rw [Nat.add_mul,quot] at hh
  have hb := Nat.lt_trans hz (lt_index hk (by omega : 0<z))
  have hm := step_le (by omega : 3≤t)
  rw [show t-1=k*z by omega] at hm
  exact ⟨hh,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.offset_not_even
#print axioms A211384Rounding.Prior.offset_ratio
#print axioms A211384Rounding.Prior.offset_upper
#print axioms A211384Rounding.Prior.offset_jump
