import A211384Track22FiniteSixCost

/-!
# A cubic upper bound at all odd moduli with six primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.six_odd (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hu : t<u) (hv : u<v)
    (hx : 0<x) (hc : SixCover p r s t u v (r*(s*(t*(u*(v*x))))))
    (he : d=p*(r*(s*(t*(u*(v*x)))))) (hn : d≤n) :
    a (r*(s*(u*(v*x))))*a (u*(r*(s*(t*x))))*modulus d≤a (d-1)^3 := by
  have ha := Nat.mul_pos (by omega : 0<u) (Nat.mul_pos (by omega : 0<v) hx)
  have hb := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s)
    (Nat.mul_pos (by omega : 0<t) hx))
  have h₁ := h.span_fee_high hp hr hs ht ha hl hi hj hk he hn
  have h₂ := h.six_odd_pair (odd_prime_not_even hp hl) hl (by omega : p<u) hv hb
    (by rw [he] at hn;exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hn)
  rw [show p*(u*(v*(r*(s*(t*x)))))=d by rw [he];ac_rfl] at h₂
  have h₃ := hc.modulus_bound hr.large hs.large ht.large (by omega) (by omega)
    (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) ha))) rfl
    (by rw [Nat.mul_left_comm r s]) (by rw [Nat.mul_left_comm s t,Nat.mul_left_comm r t])
    (by exact (show r*(s*(t*(u*(v*x))))=u*(v*(r*(s*(t*x)))) by ac_rfl))
    (by exact (show r*(s*(t*(u*(v*x))))=v*(u*(r*(s*(t*x)))) by ac_rfl)) hp
  rw [←he] at h₃
  unfold spanFee at h₁
  rw [Nat.pow_succ]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h₃) (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.mul_le_mul h₁ h₂))

theorem six_odd_pay (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hu : t<u)
    (hv : u<v) (hx : 0<x) :
    8*(p*(r*(s*(t*(u*(v*x))))))≤a (r*(s*(u*(v*x))))*a (u*(r*(s*(t*x)))) := by
  have ha := Nat.mul_le_mul (by omega : 4≤r) (Nat.mul_le_mul (by omega : 5≤s)
    (Nat.mul_le_mul (by omega : 1≤u) (Nat.mul_le_mul (by omega : 1≤v) hx)))
  have hb := Nat.mul_le_mul (by omega : 1≤u) (Nat.mul_le_mul (by omega : 4≤r)
    (Nat.mul_le_mul (by omega : 5≤s) (Nat.mul_le_mul (by omega : 1≤t) hx)))
  have hh := Nat.mul_le_mul (corner_linear (by omega : 15≤r*(s*(u*(v*x)))))
    (corner_linear (by omega : 15≤u*(r*(s*(t*x)))))
  have he := Nat.mul_le_mul (by decide : 8≤3*3)
    (Nat.mul_le_mul hi.le (Nat.mul_pos (by omega : 0<s) (Nat.mul_pos (by omega : 0<u) hx)))
  rw [Nat.mul_one] at he
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (r*(s*(t*(u*(v*x))))) he) (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hh))

end A211384Rounding
#print axioms A211384Rounding.Prior.six_odd
#print axioms A211384Rounding.six_odd_pay
