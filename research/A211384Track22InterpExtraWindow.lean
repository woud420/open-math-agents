import A211384Track22InterpExtraCount

/-!
# An unconditional transfer rule for square estimates on one-sided peaks
-/
namespace A211384Rounding

variable {p q z k b : Nat}

theorem Peak.interp_extra_window (h : Peak p q z) (hz : 26≤z) (hk : 0<k) (hb : 0<b)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a z^2≤a (z-1)^2*Q p z*b^2)
    (hu : 4*k^4*b^6≤Q p z) (hv : 4*(k*b^2)+4≤z) :
    k*a z≤Q p (q*z)*a (z-1) := by
  have hc := h.crossing (by omega)
  have hl := hc.loss_slots
  have hp := hc.hp
  have hq := hc.hq
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
    (by omega : 0<z))
  have hj := Nat.lt_of_lt_of_le hm hc.slots_ge
  have hg : 0<k*b^2 := Nat.mul_pos hk (Nat.pow_pos hb)
  rcases h.step_branch hz hs hf with ⟨he,he'⟩|⟨v,_,hi,ht⟩
  · rw [he,he',Nat.one_mul] at hl
    exact interp_extra_count_small hh hu (Nat.le_trans hl (Nat.mul_le_mul_right _
      (by omega))) hk hb
  by_cases he : k*b^2≤v
  · exact interp_extra_count_large hl hj (q_pos (by omega) (by omega)) he hh ht
      (positive (by omega))
  have hv' := (step_half_count hi).resolve_right (by omega)
  exact interp_extra_count_small hh hu (Nat.le_trans (Nat.le_mul_of_pos_left _ hm)
    (Nat.le_trans hl (Nat.mul_le_mul_right _ (by omega)))) hk hb

end A211384Rounding
#print axioms A211384Rounding.Peak.interp_extra_window
