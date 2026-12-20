import A211384Track22FiniteSixPair

/-!
# Retaining a square-root term in the even case
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.six_even_sqrt (h : Prior n)
    (hr : IsPrime r) (hs : IsPrime s) (hu : IsPrime u)
    (hl : 3≤r) (hi : r<s) (hj : s<t) (hk : t<u) (hv : u<v) (hm : 7≤t) (hu' : 11≤u)
    (hx : 0<x) (hc : SixCover 2 r s t u v (r*(s*(t*(u*(v*x))))))
    (he : d=2*(r*(s*(t*(u*(v*x)))))) (hn : d≤n) (hd : 2869≤d) :
    a (Nat.sqrt d)*d*modulus d≤a (d-1)^3 := by
  have ha := Nat.mul_pos (by omega : 0<t) (Nat.mul_pos (by omega : 0<v) hx)
  have hb := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s)
    (Nat.mul_pos (by omega : 0<u) hx))
  have h₁ := h.span_odd hr hs hu hl hi (by omega) hu' ha
    (by rw [Nat.mul_left_comm u t,←he];omega : 5*(2*(r*(s*(u*(t*(v*x))))))≤6*(d-1))
    (by omega) (by rwa [Nat.mul_left_comm u t,←he])
  let y := r*(s*(u*x))
  have hy : 32*t≤v*y := by
    have h₁ := Nat.mul_le_mul hl (Nat.mul_le_mul (by omega : 4≤s) (Nat.mul_le_mul hu' hx))
    have he' := Nat.mul_le_mul (by omega : 32≤r*(s*(u*x))) (by omega : t≤v)
    rwa [Nat.mul_comm _ v] at he'
  have h₅ := Nat.mul_le_mul_right y (by omega : t≤v)
  have h₆ := Nat.mul_le_mul_right (v*y) (by omega : 7≤t)
  have h₇ : d=2*(t*(v*y)) := by rw [he];unfold y;ac_rfl
  have h₈ := Nat.le_mul_of_pos_right t hb
  have h₂ := h.six_even_pair (by change t≤t*y at h₈;omega : 1<t*y) h₅
    (by omega : 6*(v*y)≤d-1) (by omega)
  have hj' := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (six_even_root hy h₇))) h₂
  unfold y at hj'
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
    (Nat.mul_le_mul (Nat.mul_le_mul h₁ hj') h₄))

end A211384Rounding
#print axioms A211384Rounding.Prior.six_even_sqrt
