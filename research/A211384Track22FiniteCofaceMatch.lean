import A211384Track22FiniteCofaceRepeat

/-!
# Matching levels of two different exceptional factors precisely
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_debt_left (hp : 1<p) (hq : 0<q) (hz : 0<z) (b t : Nat) :
    (residual (requirement p q z) b).factorization t ≤ (Q p z).factorization t := by
  have hh := q_pos (Nat.zero_lt_of_lt hp) hz
  rw [need_eq hp hq hz]
  exact joint_value_dvd (Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) hh)) hh
    (Nat.dvd_trans (residual_dvd ..) (residual_dvd ..)) t

theorem face_match (hp : 1<p) (hq : 1<q) (hz : 0<z) (hb : 0<b)
    (hi : i∣z) (hj : j∣z) (ht : IsPrime t) (hm : 0<m) :
    t^m∣residual (cornerRaw p q z i j) b ↔
      (faceTrim p z i).factorization t+(faceTrim q z j).factorization t+m≤
        (residual (requirement p q z) b).factorization t := by
  have hp' := Nat.zero_lt_of_lt hp
  have hq' := Nat.zero_lt_of_lt hq
  have hx := face_trim_pos hp' hz hi
  have hy := face_trim_pos hq' hz hj
  have hv := Nat.pos_of_dvd_of_pos (residual_dvd _ b) (requirement_pos hp' hq' hz)
  rw [face_trim_exact hp hq hz hb hi hj,
    (prime_iff.mp ht).pow_dvd_iff_le_factorization
      (Nat.pos_of_dvd_of_pos (residual_dvd ..) hv).ne',
    joint_value_residual hv (Nat.mul_pos hx hy),joint_value_mul hx hy]
  omega

theorem FaceMark.meet (h : FaceMark p z t n i) (h' : FaceMark q z t k j)
    (hp : 1<p) (hq : 1<q) (hz : 0<z) (hb : 0<b)
    (ht : IsPrime t) (hm : 0<m)
    (hh : n+k+m≤(residual (requirement p q z) b).factorization t) :
    t^m∣residual (cornerRaw p q z i j) b :=
  (face_match hp hq hz hb h.1.2.2 h'.1.2.2 ht hm).mpr (Nat.le_trans
    (Nat.add_le_add_right (Nat.add_le_add h.2.1 h'.2.1) _) hh)

end A211384Rounding
#print axioms A211384Rounding.face_debt_left
#print axioms A211384Rounding.face_match
#print axioms A211384Rounding.FaceMark.meet
