import A211384Track22FiniteSpanBucketPower

/-!
# A large multiplier at the deletion of the largest prime
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_bucket_last (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t) (hu : IsPrime u)
    (hx : 0<x) (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hj' : t<u)
    (hc : SpanFive p r s t u x) (heq : d=p*(r*(s*(t*(u*x))))) (hn : d≤n)
    (hh : a (d-1)^2<4*modulus d) :
    a (r*(s*(t*(x/u)))) < 4*multiplier (p*(r*(s*(t*x)))) := by
  by_cases hm : u∣p*(r*(s*(t*x)))
  · have ht' : ∀ j, 0<j → j<u → ¬u∣j :=
      fun j h₁ h₂ h₃ => Nat.not_le_of_lt h₂ (Nat.le_of_dvd h₁ h₃)
    have hc' := fun {j b : Nat} (h₁ : 0<j) (h₂ : j<u) (hv : u∣j*b) =>
      (hu.coprime_of_not_dvd (ht' j h₁ h₂)).dvd_of_dvd_mul_left hv
    obtain ⟨y,hy⟩ := hc' (by omega : 0<t) (by omega)
      (hc' (by omega : 0<s) (by omega)
      (hc' (by omega : 0<r) (by omega)
      (hc' (by omega : 0<p) (by omega) hm)))
    subst x
    have hy' := Nat.pos_of_mul_pos_left hx
    have hv := h.span_bucket_repeat hp hr hs ht hy' hl hi hj hk (by omega) hc heq hn hh
    have hz := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s)
      (Nat.mul_pos (by omega : 0<t) hy'))
    apply Nat.lt_of_mul_lt_mul_left (a:=Q p (r*(s*(t*y))))
    have h₁ := Nat.mul_le_mul_left r (Nat.mul_le_mul_left s
      (Nat.mul_le_mul_right y (Nat.mul_le_mul (by omega : p≤u) (by omega : t≤u))))
    rw [Nat.mul_assoc p t,Nat.mul_assoc u u,Nat.mul_left_comm s p,Nat.mul_left_comm r p] at h₁
    rw [Nat.mul_div_cancel_left _ (by omega : 0<u),quot]
    exact Nat.lt_of_le_of_lt (term_mono h₁)
      (by rw [Nat.mul_comm (Q ..),Nat.mul_assoc];exact hv)
  have hv := h.span_bucket_once hp hr hs ht hx hl hi hj hk (by omega) hc heq hn hm hh
  have h₂ := Nat.mul_le_mul (by omega : t≤u) (Nat.div_le_self x u)
  exact Nat.lt_of_le_of_lt (term_mono (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₂))) hv

end A211384Rounding
#print axioms A211384Rounding.Prior.span_bucket_last
