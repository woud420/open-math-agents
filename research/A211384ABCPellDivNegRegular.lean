import Mathlib.Tactic

/-!
# A negative slope cannot give a zero resultant

Write d=2DR and P=DR+2j. The resultant equation first forces P<0
and then aP+bd>d²/2. Both rational slopes coming from its vanishing
give t>0, contradicting the prescribed negative sign.
-/

namespace A211384ABC.DivGap

set_option maxHeartbeats 1600000

theorem opposite {a b d P U V z W T : ℤ} (ha : 0<a) (hd : 0<d)
    (hb : d<b) (hw : 1≤W) (ht : T<0)
    (he : z*(4*a*U^2-4*b*U*V-(2*P-d)*V^2)= -4*(d*U+P*V))
    (hu : T=z*U) (hv : W+1=z*V) :
    4*a*P^2+4*b*P*d-(2*P-d)*d^2≠0 := by
  intro hr
  have h : P*(4*(a*P+b*d)-2*d^2)<0 := by
    linarith only [hr,show 0<d^3 by positivity]
  have hp : P<0 := by
    by_contra! hn
    apply h.not_ge
    apply mul_nonneg hn
    nlinarith only [mul_nonneg ha.le hn,mul_lt_mul_of_pos_right hb hd,sq_nonneg d]
  have h₁ : 2*d^2<4*(a*P+b*d) := by
    by_contra! hn
    exact h.not_ge (mul_nonneg_of_nonpos_of_nonpos hp.le (by omega))
  have h₂ : d^2<(a*P+b*d)*(W+1) := by
    have h₂' : 0<a*P+b*d := by linarith only [h₁,sq_nonneg d]
    linarith only [h₁,mul_le_mul_of_nonneg_left hw h₂'.le]
  have h₃ : (d*T+P*(W+1))*(a*d*T-(a*P+b*d)*(W+1)+d^2)=0 := by
    apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
    rw [hu,hv]
    linear_combination z*d^2*he-z^2*V^2*hr
  exact mul_ne_zero
    (add_neg (mul_neg_of_pos_of_neg hd ht) (mul_neg_of_neg_of_pos hp (by omega))).ne
    (show a*d*T-(a*P+b*d)*(W+1)+d^2≠0 by
      have := mul_neg_of_pos_of_neg (mul_pos ha hd) ht
      omega) h₃

theorem regular_neg {H s R D t u v g : ℕ} {j : ℤ}
    (hH : 1≤H) (hd : 0<D) (hs : 0<s) (hr : 0<R) (ht : 1≤t)
    (hu : t=g*u) (hv : H+1=g*v)
    (he : (g:ℤ)*(2*D*s*(-(u:ℤ))^2-2*D*(s+R)*(-(u:ℤ))*v-j*v^2)=
      -(2*D*R*(-(u:ℤ)))-(D*R+2*j)*v) :
    2*D*s*(D*R+2*j)^2+2*D*(s+R)*(D*R+2*j)*(2*D*R)-j*(2*D*R)^2≠0 := by
  intro h
  apply opposite (a:=2*(D:ℤ)*s) (d:=2*(D:ℤ)*R) (b:=2*(D:ℤ)*(s+R))
    (P:=D*R+2*j) (W:=H) (T:=-(t:ℤ)) (z:=g) (U:=-(u:ℤ)) (V:=v)
    (by positivity) (by positivity) (by rw [mul_add]; exact lt_add_of_pos_left _ (by positivity))
    (by omega) (by omega) _ _ (by exact_mod_cast hv)
  · linear_combination 4*h
  · linear_combination 4*he
  rw [hu,Nat.cast_mul,mul_neg]

end A211384ABC.DivGap
#print axioms A211384ABC.DivGap.regular_neg
