import A211384Track22FiniteSevenTriple

/-!
# Two triples at an even modulus with seven distinct primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.seven_even (h : Prior n)
    (hr : IsPrime r) (hs : IsPrime s) (hv : IsPrime v)
    (hl : 3≤r) (hi : r<s) (hj : s<t) (hk : t<u) (hm : u<v) (hw : v<w)
    (ht : 7≤t) (hu : 11≤u) (hx : 0<x)
    (hc : SevenCover 2 r s t u v w (r*(s*(t*(u*(v*(w*x)))))))
    (he : d=2*(r*(s*(t*(u*(v*(w*x))))))) (hn : d≤n) (hd : 2869≤d) :
    d*a (Nat.sqrt d)*modulus d≤a (d-1)^3 := by
  have ha := Nat.mul_pos (by omega : 0<t) (Nat.mul_pos (by omega : 0<u)
    (Nat.mul_pos (by omega : 0<w) hx))
  have hb := Nat.mul_le_mul hl (Nat.mul_le_mul (by omega : 4≤s)
    (Nat.mul_le_mul (by omega : 12≤v) hx))
  have he' : 2*(r*(s*(v*(t*(u*(w*x))))))=d := by rw [he];ac_rfl
  have h₁ := h.span_odd hr hs hv hl hi (by omega) (by omega) ha
    (by rw [he'];omega : 5*(2*(r*(s*(v*(t*(u*(w*x)))))))≤6*(d-1))
    (by omega) (by rwa [he'])
  have h₂ := h.seven_even_triple ht hu hk (by omega : u<w) (by omega : 32≤r*(s*(v*x)))
    (by rw [he];ac_rfl : d=2*(t*(u*(w*(r*(s*(v*x))))))) hn
  have h₃ := hc.modulus_bound hr.large hs.large (by omega) (by omega) hv.large (by omega)
    (by omega)
    (show r*(s*(t*(u*(v*(w*x)))))=r*(s*(v*(t*(u*(w*x))))) by ac_rfl)
    (show r*(s*(t*(u*(v*(w*x)))))=s*(r*(v*(t*(u*(w*x))))) by ac_rfl)
    (show r*(s*(t*(u*(v*(w*x)))))=t*(u*(w*(r*(s*(v*x))))) by ac_rfl)
    (show r*(s*(t*(u*(v*(w*x)))))=u*(t*(w*(r*(s*(v*x))))) by ac_rfl)
    (show r*(s*(t*(u*(v*(w*x)))))=v*(r*(s*(t*(u*(w*x))))) by ac_rfl)
    (show r*(s*(t*(u*(v*(w*x)))))=w*(t*(u*(r*(s*(v*x))))) by ac_rfl) twoPrime
  rw [←he] at h₃
  rw [Nat.pow_succ,Nat.pow_two]
  have h₄ := term_mono (by omega : r*(s*(t*(u*(v*(w*x)))))≤d-1)
  exact Nat.le_trans (Nat.mul_le_mul_left _ h₃) (Nat.le_trans (Nat.le_of_eq (by rw [he];ac_rfl))
    (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₄))

end A211384Rounding
#print axioms A211384Rounding.Prior.seven_even
