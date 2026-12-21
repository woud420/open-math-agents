import A211384Track22FiniteGreedyOriginOrbitCompare

/-!
# Pairwise exit demands as fluctuations of lower and upper mixed faces
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originOrbitFaces (p r s x : Nat) :=
  H p r x*G p s x*(H p s (p*x)*G p r (p*x))

def originOrbitRebate (p r s x : Nat) :=
  H p s x*G p r x*(H p r (p*x)*G p s (p*x))

theorem origin_orbit_face (hp : 1<p) (hr : 1<r) (hx : 0<x) :
    Q p (r*x)*G p r x=H p r x*Q p x := by
  have hp' := Nat.zero_lt_of_lt hp
  have hr' := Nat.zero_lt_of_lt hr
  have hn := Nat.mul_pos (Nat.mul_pos hp' hr') hx
  have hd : L p r x∣a (p*r*x) := Nat.dvd_trans (pair_mod hp hr hx)
    (by rw [←multiplier_eq hn];exact Nat.dvd_mul_left ..)
  apply Nat.eq_of_mul_eq_mul_right (pair_pos hp' hr' hx)
  rw [Nat.mul_assoc,pair_eq,Nat.mul_right_comm (H ..),H,Nat.div_mul_cancel hd]
  rw [Nat.mul_comm (Q p x),Nat.mul_right_comm (Q r x),quot,
    ←Nat.mul_assoc,quot,Nat.mul_assoc p r]

theorem origin_orbit_face_value (hp : 1<p) (hr : 1<r) (hx : 0<x) (t : Nat) :
    (Q p (r*x)).factorization t+(G p r x).factorization t=
      (H p r x).factorization t+(Q p x).factorization t := by
  have hp' := Nat.zero_lt_of_lt hp
  have hr' := Nat.zero_lt_of_lt hr
  have hg : 0<G p r x := Nat.gcd_pos_of_pos_left _ (q_pos hp' hx)
  have hh := Nat.mul_pos (q_pos hp' (Nat.mul_pos hr' hx)) hg
  rw [origin_orbit_face hp hr hx] at hh
  rw [←origin_value_mul (q_pos hp' (Nat.mul_pos hr' hx)) hg,
    ←origin_value_mul (Nat.pos_of_mul_pos_right hh) (q_pos hp' hx),origin_orbit_face hp hr hx]

theorem origin_orbit_face_pos (hp : 1<p) (hr : 1<r) (hs : 1<s) (hx : 0<x) :
    0<originOrbitFaces p r s x := by
  have hp' := Nat.zero_lt_of_lt hp
  have aux {y q : Nat} (hy : 0<y) (hq : 1<q) : 0<H p q y := by
    have he := Nat.mul_pos (q_pos hp' (Nat.mul_pos (Nat.zero_lt_of_lt hq) hy))
      (show 0<G p q y from Nat.gcd_pos_of_pos_left _ (q_pos hp' hy))
    rw [origin_orbit_face hp hq hy] at he
    exact Nat.pos_of_mul_pos_right he
  exact Nat.mul_pos (Nat.mul_pos (aux hx hr) (Nat.gcd_pos_of_pos_left _ (q_pos hp' hx)))
    (Nat.mul_pos (aux (Nat.mul_pos hp' hx) hs)
      (Nat.gcd_pos_of_pos_left _ (q_pos hp' (Nat.mul_pos hp' hx))))

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_face
#print axioms A211384Rounding.origin_orbit_face_value
#print axioms A211384Rounding.origin_orbit_face_pos
