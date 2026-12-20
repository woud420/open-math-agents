import A211384Track22FiniteHalfFour

/-!
# Three-prime moduli up to twice the cutoff
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem half_triple (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hl : p<q)
    (hk : q<r) (hx : 0<x) (hc : ThreePrimesOnly p q r x)
    (hd : 3000<p*(q*(r*x))) (he : p*(q*(r*x))≤2*w) :
    8*(p*(q*(r*x)))*modulus (p*(q*(r*x)))≤a w^3 := by
  have ha := hp.large
  have h₁ := small_scale (Nat.mul_pos (by omega : 0<q) (Nat.mul_pos (by omega : 0<r) hx))
    ha he
  have h₂ := small_scale (Nat.mul_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<r) hx))
    hq.large (by rw [Nat.mul_left_comm];exact he : q*(p*(r*x))≤2*w)
  have h₃ := small_scale (Nat.mul_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<q) hx))
    hr.large (by rw [Nat.mul_left_comm r p,Nat.mul_left_comm r q];exact he : r*(p*(q*x))≤2*w)
  have h₄ := small_mod_three hp hq hr hx hc
  have hv : 15≤r*x := by
    by_contra! hh
    have ht := Nat.le_mul_of_pos_right r hx
    have := Nat.mul_le_mul (by omega : p≤14) (Nat.mul_le_mul (by omega : q≤14)
      (by omega : r*x≤14))
    omega
  have ht : 72≤q*(r*x) := by
    by_contra! hh
    have := Nat.le_mul_of_pos_right q (by omega : 0<r*x)
    have hv' : q≤4 := by
      have := Nat.mul_le_mul_left q hv
      omega
    have := Nat.mul_le_mul (by omega : p≤4) (by omega : q*(r*x)≤72)
    omega
  have h₅ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
  have h₆ : 216*x≤a (q*x)*a (r*x) := by
    have hi := Nat.le_mul_of_pos_right q hx
    have hu := Nat.mul_le_mul (Nat.le_of_lt (above (by omega : 1<q*x))) (corner_linear hv)
    refine Nat.le_trans ?_ hu
    exact Nat.le_trans (Nat.mul_le_mul_right x (Nat.mul_le_mul_left 3 ht)) (Nat.le_of_eq (by ac_rfl))
  rw [Nat.mul_assoc (modulus ..)] at h₄
  have h₇ := Nat.le_trans (Nat.mul_le_mul_left _ h₆) h₄
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<27)
  rw [Nat.pow_succ,Nat.pow_two,show 27=3*3*3 by decide]
  rw [show 216=3*3*3*8 by decide] at h₇
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul_left (p*q*r) h₇)
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₅ (Nat.le_of_eq (by ac_rfl)))))

end A211384Rounding
#print axioms A211384Rounding.half_triple
