import A211384Track22FiniteSixOdd

/-!
# A triple and a pair at a six-prime even modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.six_even (h : Prior n)
    (hr : IsPrime r) (hs : IsPrime s) (hu : IsPrime u)
    (hl : 3≤r) (hi : r<s) (hj : s<t) (hk : t<u) (hv : u<v) (hm : 7≤t) (hu' : 11≤u)
    (hx : 0<x) (hc : SixCover 2 r s t u v (r*(s*(t*(u*(v*x))))))
    (he : d=2*(r*(s*(t*(u*(v*x)))))) (hn : d≤n) (hd : 2869≤d) :
    a (t*(r*(s*(u*x))))*d*modulus d≤a (d-1)^3 := by
  have ha := Nat.mul_pos (by omega : 0<t) (Nat.mul_pos (by omega : 0<v) hx)
  have hb := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s)
    (Nat.mul_pos (by omega : 0<u) hx))
  have h₁ := h.span_odd hr hs hu hl hi (by omega) hu' ha
    (by rw [Nat.mul_left_comm u t,←he];omega : 5*(2*(r*(s*(u*(t*(v*x))))))≤6*(d-1))
    (by omega) (by rwa [Nat.mul_left_comm u t,←he])
  have h₂ := h.slot_pair (by omega : 3≤t) (by omega : 7≤v) (by omega) hb
    (by rw [he];ac_rfl : d=2*(t*(v*(r*(s*(u*x)))))) hn
  have h₃ := hc.modulus_bound hr.large hs.large (by omega) hu.large (by omega)
    (by have : 0<2*(r*(s*(t*(u*(v*x))))) := by omega
        exact Nat.pos_of_mul_pos_left this)
    (show r*(s*(t*(u*(v*x))))=r*(s*(u*(t*(v*x)))) by ac_rfl)
    (show r*(s*(t*(u*(v*x))))=s*(r*(u*(t*(v*x)))) by ac_rfl)
    (show r*(s*(t*(u*(v*x))))=t*(v*(r*(s*(u*x)))) by ac_rfl)
    (show r*(s*(t*(u*(v*x))))=u*(r*(s*(t*(v*x)))) by ac_rfl)
    (show r*(s*(t*(u*(v*x))))=v*(t*(r*(s*(u*x)))) by ac_rfl) twoPrime
  rw [←he] at h₃
  rw [Nat.pow_succ,Nat.pow_two]
  have h₄ := term_mono (by omega : r*(s*(t*(u*(v*x))))≤d-1)
  exact Nat.le_trans (Nat.mul_le_mul_left _ h₃) (Nat.le_trans (Nat.le_of_eq (by rw [he];ac_rfl))
    (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₄))

end A211384Rounding
#print axioms A211384Rounding.Prior.six_even
