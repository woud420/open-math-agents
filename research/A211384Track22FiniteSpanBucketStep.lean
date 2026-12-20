import A211384Track22FiniteSpanBucketLast

/-!
# A strict restriction at the deletion of the largest prime
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_bucket_step (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t) (hu : IsPrime u)
    (hx : 0<x) (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hj' : t<u)
    (hc : SpanFive p r s t u x) (heq : d=p*(r*(s*(t*(u*x))))) (hn : d≤n)
    (hh : a (d-1)^2<4*modulus d) :
    a (r*(s*t)) < 4*multiplier (p*(r*(s*(t*x)))) := by
  by_cases hm : u∣p*(r*(s*(t*x)))
  · have ht' : ∀ j, 0<j → j<u → ¬u∣j :=
      fun j h₁ h₂ h₃ => Nat.not_le_of_lt h₂ (Nat.le_of_dvd h₁ h₃)
    have hc' := fun {j b : Nat} (h₁ : 0<j) (h₂ : j<u) (hv : u∣j*b) =>
      (hu.coprime_of_not_dvd (ht' j h₁ h₂)).dvd_of_dvd_mul_left hv
    have h₁ := hc' (by omega : 0<t) (by omega)
      (hc' (by omega : 0<s) (by omega)
      (hc' (by omega : 0<r) (by omega)
      (hc' (by omega : 0<p) (by omega) hm)))
    have h₂ := h.span_bucket_last hp hr hs ht hu hx hl hi hj hk hj' hc heq hn hh
    exact Nat.lt_of_le_of_lt (term_mono (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_right _ (Nat.div_pos (Nat.le_of_dvd hx h₁) (by omega)))))) h₂
  have hv := h.span_bucket_once hp hr hs ht hx hl hi hj hk (by omega) hc heq hn hm hh
  have h₂ := Nat.le_trans (Nat.le_of_lt hj') (Nat.le_mul_of_pos_right _ hx)
  exact Nat.lt_of_le_of_lt (term_mono (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₂))) hv

theorem span_multiplier_smooth (hm : 3≤m) (hv : b<4*multiplier m) :
    b*(a m-a (m-1)) < 4*a m := by
  have ht := step_le hm
  have ha := Nat.mul_lt_mul_of_pos_right hv (modulus_pos m)
  rw [Nat.mul_assoc,multiplier_eq (by omega)] at ha
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) ha

end A211384Rounding
#print axioms A211384Rounding.Prior.span_bucket_step
#print axioms A211384Rounding.span_multiplier_smooth
