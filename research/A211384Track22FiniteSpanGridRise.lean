import A211384Track22FiniteSpanGridCrowd
import A211384Track22OriginTall
import A211384Track22Dyadic

/-!
# A multiplicative lower bound at the opposite prime from a binary drop
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat}

theorem SpanFall.rise (h : SpanFall q z) (hq : 4*2^k≤q) :
    Q 2 (z-1)^k*a z≤a (q*z-1) := by
  have hz := h.2.1
  have h₁ := Nat.mul_le_mul_right (z-1) hq
  have h₂ := Nat.le_mul_of_pos_right q (by omega : 0<z)
  have h₃ := h.1.pair.right.large
  rw [Nat.mul_comm 4,Nat.mul_assoc,Nat.mul_sub q,Nat.mul_one] at h₁
  have h₄ := h.1.before.repeat_odd (by omega : 1<z-1) (by decide : 0<3) (by decide)
    (m:=k) (v:=q*z-1) (by change 2^k*(4*(z-1))≤_;omega) (by rw [Nat.mul_assoc];omega)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega))) h₄

theorem Peak.span_grid_rise (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 4*2^k≤q) :
    Q 2 (z-1)^k*a (z-1)<7*Q q z := by
  have ha := (h.area_short hz hs hf hh).fall (h.crossing (by omega))
    (by have := step_base_size (by omega : 26≤z);omega) hd
  have hb := (show SpanFall q z from ⟨h,hz,hd⟩).rise hq
  apply Nat.lt_of_mul_lt_mul_right (a:=a z)
  rw [Nat.mul_right_comm,Nat.mul_comm _ (a (z-1)),Nat.mul_assoc 7,quot]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hb) (ha.jump h)

theorem Peak.span_grid_rise_pow (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 4*2^k≤q) :
    a (z-1)^(2*k+1)<7*12^k*Q q z := by
  have hv := slot_gcd h
  have h₁ := step_base_size (by omega : 26≤z)
  have h₂ : a (z-1)≤2*Q 2 z := by omega
  have h₃ : a (z-1)^2≤12*Q 2 (z-1) := by
    rw [Nat.pow_two]
    have ht := Nat.mul_le_mul_right (a (z-1)) h₂
    rw [Nat.mul_assoc] at ht
    omega
  rw [Nat.pow_succ,Nat.pow_mul,Nat.mul_comm 7, Nat.mul_assoc (12^k)]
  have h₄ := Nat.pow_le_pow_left h₃ k
  rw [Nat.mul_pow] at h₄
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h₄)
    (by
      rw [Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (h.span_grid_rise hz hs hf hh hd hq) (Nat.pow_pos (by decide)))

end A211384Rounding
#print axioms A211384Rounding.SpanFall.rise
#print axioms A211384Rounding.Peak.span_grid_rise
#print axioms A211384Rounding.Peak.span_grid_rise_pow
