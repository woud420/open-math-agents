import A211384Track22FiniteSevenOddTriple

/-!
# An odd base with the fifth prime above the square of the first
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.seven_odd (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hu : t<u) (hv : u<v) (hw : v<w)
    (hx : 0<x) (hg : p*p<u)
    (hc : SevenCover p r s t u v w (r*(s*(t*(u*(v*(w*x)))))))
    (he : d=p*(r*(s*(t*(u*(v*(w*x))))))) (hn : d≤n) :
    a (r*(s*(u*(v*(w*x)))))*a (u*(v*(r*(s*(t*x)))))*modulus d≤a (d-1)^3 := by
  have ha := Nat.mul_pos (by omega : 0<u) (Nat.mul_pos (by omega : 0<v)
    (Nat.mul_pos (by omega : 0<w) hx))
  have hb := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s)
    (Nat.mul_pos (by omega : 0<t) hx))
  have h₁ := h.span_fee_high hp hr hs ht ha hl hi hj hk he hn
  have h₄ := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hg
    (Nat.mul_pos (by omega : 0<v) (Nat.mul_pos (by omega : 0<w) hb))) (by omega : 0<p)
  rw [Nat.mul_assoc p p,show p*(u*(v*(w*(r*(s*(t*x))))))=d by rw [he];ac_rfl] at h₄
  have h₅ := Nat.le_mul_of_pos_right u (Nat.mul_pos (by omega : 0<v) hb)
  have h₂ := h.seven_odd_triple (odd_prime_not_even hp hl) hl
    (by omega : 1<u*(v*(r*(s*(t*x))))) (Nat.mul_le_mul_left u (Nat.mul_le_mul_right _ hw.le))
    (Nat.mul_le_mul_right _ hv.le) (by omega : p*(p*(p*(v*(w*(r*(s*(t*x)))))))≤d-1) (by omega)
  have h₃ := hc.modulus_bound hr.large hs.large ht.large (by omega) (by omega) (by omega)
    (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) ha))) rfl
    (show r*(s*(t*(u*(v*(w*x)))))=s*(r*(t*(u*(v*(w*x))))) by ac_rfl)
    (show r*(s*(t*(u*(v*(w*x)))))=t*(r*(s*(u*(v*(w*x))))) by ac_rfl)
    (show r*(s*(t*(u*(v*(w*x)))))=u*(v*(w*(r*(s*(t*x))))) by ac_rfl)
    (show r*(s*(t*(u*(v*(w*x)))))=v*(u*(w*(r*(s*(t*x))))) by ac_rfl)
    (show r*(s*(t*(u*(v*(w*x)))))=w*(u*(v*(r*(s*(t*x))))) by ac_rfl) hp
  rw [←he] at h₃
  unfold spanFee at h₁
  rw [Nat.pow_succ]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h₃) (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.mul_le_mul h₁ h₂))

end A211384Rounding
#print axioms A211384Rounding.Prior.seven_odd
