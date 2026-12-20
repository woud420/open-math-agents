import A211384Track22FiniteTieForceFraction

/-!
# All small sources together leave room for a fourth root of the upper endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_common_price (h : Prior n) (hp : TieLeast p (p*x))
    (hx : 1<x) (hs : SmallFour (p*x)) (hu : p*x≤2*u) (hv : 5*(p*x)≤6*v)
    (hn : v<n) :
    a x^3*tieCommon p x^4≤(a u*a v)^3 := by
  have ht := tie_total_pos hx
  have hh := h.tie_weighted_price hp (by omega) hs hu hv hn
  have h₁ := Nat.pow_le_pow_left hh 3
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm (tieTotal x),Nat.pow_mul,
      ←Nat.pow_mul (a u*a v),Nat.mul_comm (tieTotal x),Nat.pow_mul] at h₁
  have h₂ := Nat.le_of_dvd (Nat.pow_pos (tie_weighted_positive hp.1.large x) (n:=3))
    (tie_root_charge (Nat.pow_pos (tie_weighted_positive hp.1.large x)) (4*tieTotal x)).2
  change tieCommon p x^(4*tieTotal x)≤_ at h₂
  rw [Nat.pow_mul] at h₂
  have hs := Nat.le_trans (Nat.mul_le_mul_left _ h₂) h₁
  rw [←Nat.mul_pow] at hs
  exact Nat.le_of_not_lt (fun he=>Nat.not_lt_of_ge hs (Nat.pow_lt_pow_left he ht.ne'))

theorem Prior.tie_common_cap (h : Prior n) (hp : TieLeast p (p*x))
    (hx : 1<x) (hs : SmallFour (p*x)) (hu : p*x≤2*u) (hv : 5*(p*x)≤6*v)
    (hn : v<n) (hb : b^4≤a v) :
    b*(tieCommon p x*a x)≤a u*a v := by
  have hh := h.tie_common_price hp hx hs hu hv hn
  have hm := Nat.mul_le_mul_right x hp.1.large
  have h₁ : b^4*a x≤a u*a v := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (term_mono (by omega)) hb
  have hs := Nat.mul_le_mul h₁ hh
  rw [show b^4*a x*(a x^3*tieCommon p x^4)=(b*(tieCommon p x*a x))^4 by ring,
    ←Nat.pow_succ'] at hs
  exact Nat.le_of_not_lt (fun he=>Nat.not_lt_of_ge hs (Nat.pow_lt_pow_left he (by decide)))

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_common_price
#print axioms A211384Rounding.Prior.tie_common_cap
