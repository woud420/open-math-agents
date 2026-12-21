import A211384Track22OrbitPrice

/-!
# Projecting the full peak through a smaller common index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_step (h : Peak p q z) (ht : 1<t) (hu : 0<u) (hv : 0<v)
    (ho : ¬2∣u ∨ ¬2∣v) (ha : p*z≤u*t) (hb : q*z≤v*t)
    (hc : 0<c) (hd : 1<d) (hl : c*(u*(v*t)+2*d)≤p*q*z) :
    Q c d*a z<a t := by
  have hz := h.base
  have hq := h.pair.right.large
  have hx := Nat.le_mul_of_pos_left (v*t) hu
  have hy := Nat.le_mul_of_pos_left t hv
  obtain ⟨m,hm,hm',hi,hj⟩ := odd_above (by omega : 0<d) (by omega : 0<u*(v*t))
  have he := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hj hc) hl
  have hf := Nat.le_mul_of_pos_left (m*d) hc
  have h₁ := h.before.row hc hm hd (.inr hm') he
  have h₂ := h.before.product hu hv ht ho (by omega)
  have h₃ := Nat.le_trans (Nat.mul_le_mul (term_mono ha) (term_mono hb)) h₂
  have h₄ := Nat.mul_le_mul h₁ (term_mono hi)
  rw [quot] at h₄
  have h₅ := Nat.mul_le_mul_left (Q c d) h₃
  rw [←Nat.mul_assoc (Q c d) (a (u*(v*t))),←quot p z] at h₅
  have h₆ := Nat.le_trans h₅ (Nat.mul_le_mul_right _ h₄)
  have h₇ := (value_top (by omega : 0<q) (by omega : 0<z)).mp h.loss
  unfold value at h₇
  have h₈ := Nat.lt_of_le_of_lt h₆ (Nat.mul_lt_mul_of_pos_right
    (Nat.lt_of_le_of_lt (term_mono (Nat.le_of_lt he)) h₇) (positive (by omega)))
  rw [show Q c d*(Q p z*a z*a (q*z))=Q p z*a (q*z)*(Q c d*a z) by ac_rfl] at h₈
  exact Nat.lt_of_mul_lt_mul_left h₈

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_step
