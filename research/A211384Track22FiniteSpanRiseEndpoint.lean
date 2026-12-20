import A211384Track22FiniteSpanGridPaid

/-!
# One additional doubling factor at every odd prime, starting at three
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem SpanFall.endpoint (h : SpanFall q z) (hq : 4*2^k≤q+1) :
    Q 2 (z-1)^k*a (2*z)≤a (q*z-1) := by
  have hz := h.2.1
  have h₀ := Nat.mul_le_mul_right (z-1) hq
  rw [Nat.mul_comm 4,Nat.mul_assoc,Nat.succ_mul q,Nat.mul_sub q,Nat.mul_one] at h₀
  have h₁ := Nat.le_mul_of_pos_right q (by omega : 0<z)
  have h₂ := h.1.pair.right.large
  have h₃ := h.1.before.repeat_odd (by omega : 1<z-1) (by decide : 0<3) (by decide)
    (m:=k) (v:=q*z-1) (by change 2^k*(4*(z-1))≤_;omega) (by rw [Nat.mul_assoc];omega)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega))) h₃

theorem Peak.span_rise_endpoint (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 4*2^k≤q+1) :
    (Q 2 z*a (z-1))^(k+1)<(7*6^k)*Q q z := by
  have ha := (h.area_short hz hs hf hh).fall (h.crossing (by omega))
    (by have := step_base_size (by omega : 26≤z);omega) hd
  have hb := (show SpanFall q z from ⟨h,hz,hd⟩).endpoint hq
  rw [←quot 2 z] at hb
  have hc := Nat.pow_le_pow_left hd.le k
  rw [Nat.mul_pow 6] at hc
  apply Nat.lt_of_mul_lt_mul_right (a:=a z)
  rw [Nat.pow_succ,Nat.mul_assoc (7*_),quot]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ hc))
  have h₁ := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hb) (ha.jump h)
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₁ (Nat.pow_pos (n:=k) (by decide : 0<6)))
      (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.SpanFall.endpoint
#print axioms A211384Rounding.Peak.span_rise_endpoint
