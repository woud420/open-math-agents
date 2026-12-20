import A211384Track22FiniteLaneHigh

/-!
# Combining two resets at consecutive powers of two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem even_lane_support (h : OddSupport 3 5 7 x) : OddSupport 3 5 7 (2*x) := by
  intro p hp ho hd
  rw [show 3*(5*(7*(2*x)))=2*(3*(5*(7*x))) by omega] at hd
  rcases (prime_iff.mp hp).dvd_mul.mp hd with he|he
  · have := Nat.le_of_dvd (by decide : 0<2) he
    have := hp.large
    omega
  exact h p hp ho he

theorem even_lane_upper (hx : 0<x) (hc : OddSupport 3 5 7 x)
    (hm : a (210*x)=modulus (210*x)) (ht : a (2*(210*x))=modulus (2*(210*x))) :
    a (2*(210*x))*(a (35*x)*a (21*x)*a (15*x))≤
      a (105*x)*a (140*x)*a (84*x)*a (60*x) := by
  have h₁ := lane_fee (by decide : 1<3) (by decide : 1<5) (by decide : 1<7) hx hc
    (by rwa [show 2*(3*(5*(7*x)))=210*x by omega])
  have h₂ := lane_fee (by decide : 1<3) (by decide : 1<5) (by decide : 1<7)
    (by omega : 0<2*x) (even_lane_support hc)
    (by rwa [show 3*(5*(7*(2*x)))=210*x by omega])
  have he := Nat.mul_le_mul
    (Nat.le_of_dvd (by repeat' first | apply Nat.mul_pos | apply q_pos | omega) h₁)
    (Nat.le_of_dvd (by repeat' first | apply Nat.mul_pos | apply q_pos | omega) h₂)
  rw [show 3*(5*(7*x))=105*x by omega,show 5*(7*x)=35*x by omega,
    show 3*(7*x)=21*x by omega,show 3*(5*x)=15*x by omega,
    show 3*(5*(7*(2*x)))=210*x by omega,show 5*(7*(2*x))=2*(35*x) by omega,
    show 3*(7*(2*x))=2*(21*x) by omega,show 3*(5*(2*x))=2*(15*x) by omega] at he
  rw [←quot 2 (210*x),show 140*x=2*(2*(35*x)) by omega,
    show 84*x=2*(2*(21*x)) by omega,show 60*x=2*(2*(15*x)) by omega,
    ←quot 2 (2*(35*x)),←quot 2 (2*(21*x)),←quot 2 (2*(15*x)),
    ←quot 2 (35*x),←quot 2 (21*x),←quot 2 (15*x)]
  conv => lhs; arg 1; arg 2; rw [show 210*x=2*(105*x) by omega,←quot]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (a (105*x)*a (35*x)*a (21*x)*a (15*x)) he) (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.even_lane_support
#print axioms A211384Rounding.even_lane_upper
