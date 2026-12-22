import A211384Track22ActualLog
import A211384Track22ActualFlat

/-!
# The first endpoint drop has large modulus
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.prior (h : FirstTilt n z x y) : Prior n := by
  intro p q b hp hb hi
  apply Nat.le_of_not_gt
  intro he
  have hl := hp.left.large
  have hr := hp.right.large
  rcases hp.odd with hd|hd
  · have hs := ((value_top (by omega) (by omega)).mp he)
    rw [value_symm,Nat.mul_comm p q] at hs
    rw [Nat.mul_comm p q] at hi
    exact h.before _ _ _ _ hi (tilt_of_loss hr (by omega) hb
      ((value_top (by omega) (by omega)).mpr hs))
  exact h.before _ _ _ _ hi (tilt_of_loss hl (by omega) hb he)

theorem FirstTilt.binary_pre (h : FirstTilt n z x y)
    (hb : 1 < b) (hs : 3*b ≤ t) (ht : 2*t < n) : Q 2 b ≤ Q 2 t := by
  have hv := h.previous hb le_rfl hs ht (by
    rw [Nat.mul_right_comm 2 b t,Nat.add_mul,Nat.one_mul]; omega)
  rw [←quot 2 b,←quot 2 t,Nat.mul_right_comm (Q 2 b)] at hv
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hv (positive (by omega)))
    (positive (by omega))

theorem FirstTilt.binary (h : FirstTilt n z (2*z) y) (hy : 3*z < y) :
    n = 2*y ∧ Q 2 y < Q 2 z ∧ Q 2 z ≤ Q 2 (y-1) ∧
      a z < a y - a (y-1) ∧ a z < modulus y := by
  have hz := h.base
  have ht := h.tight
  rw [Nat.mul_right_comm 2 z] at ht
  have he := Nat.le_of_mul_le_mul_right ht (by omega)
  have hn := h.floor
  have h₀ : n = 2*y := by omega
  have hl := h.loss
  rw [h₀,←quot 2 y,←quot 2 z,Nat.mul_right_comm (Q 2 z)] at hl
  have hd := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right hl)
  have hu := h.binary_pre hz (by omega : 3*z ≤ y-1) (by omega)
  have hg := crossing_step (by decide : 0 < 2) (by omega : 3 ≤ y) hu hd
  have ha := (term_mono (by omega : 2*z ≤ y)).trans_lt
    ((Nat.lt_add_of_pos_right (positive (by decide : 0 < 2))).trans_le hg)
  rw [←quot 2 z] at ha
  have hc := Nat.lt_of_mul_lt_mul_left ha
  have := step_le (by omega : 3 ≤ y)
  exact ⟨h₀,hd,hu,hc,by omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.prior
#print axioms A211384Rounding.LastFall.FirstTilt.binary_pre
#print axioms A211384Rounding.LastFall.FirstTilt.binary
