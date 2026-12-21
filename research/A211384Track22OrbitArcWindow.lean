import A211384Track22OrbitArcLong

/-!
# A quantitative loss across arbitrary multipliers in a short band
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem OrbitBand.arc_fall (h : OrbitBand k n b) (hxy : x < y) (hl : k ≤ s*x)
    (hr : t*y < n) (hc : b ≤ Q t y) :
    Q t y < Q s x ∧ Q t y*(a y-a x) < (Q s x-Q t y)*a x+b := by
  have hb := h.budget hl hr
  have hg := gap (Nat.le_of_lt hxy)
  have hh : Q t y < Q s x := by
    apply Nat.lt_of_not_ge
    intro hm
    have hv := Nat.mul_le_mul_left (Q t y) (by omega : a x+1 ≤ a y)
    rw [Nat.mul_succ,quot] at hv
    have hi := Nat.mul_le_mul_right (a x) hm
    rw [quot] at hi
    omega
  have hp := h.pos
  refine ⟨hh, ?_⟩
  rw [Nat.mul_sub,Nat.sub_mul,quot,quot]
  omega

theorem OrbitBand.arc_gain (h : OrbitBand k n b) (hxy : x < y) (hl : k ≤ s*x)
    (hr : t*y < n) (hb : b ≤ a x) (hc : (c+1)*a y ≤ Q t y) :
    Q t y+c*(a y-a x) < Q s x := by
  have hg := gap (Nat.le_of_lt hxy)
  have hv := Nat.mul_le_mul_right (a y-a x) hc
  have h₁ := Nat.le_mul_of_pos_right (a y) (by omega : 0 < a y-a x)
  have h₂ := Nat.mul_le_mul_right (a y-a x) (Nat.mul_le_mul_left c (term_mono (Nat.le_of_lt hxy)))
  rw [Nat.mul_right_comm c (a x)] at h₂
  rw [Nat.succ_mul,Nat.add_mul] at hv
  have h₃ := Nat.le_mul_of_pos_left (a y) (by omega : 0 < c+1)
  have hh := h.arc_fall hxy hl hr (by omega)
  have h₄ := Nat.lt_of_mul_lt_mul_right (by omega : c*(a y-a x)*a x < (Q s x-Q t y)*a x)
  omega

end A211384Rounding
#print axioms A211384Rounding.OrbitBand.arc_fall
#print axioms A211384Rounding.OrbitBand.arc_gain
