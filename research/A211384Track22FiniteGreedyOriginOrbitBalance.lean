import A211384Track22FiniteGreedyOriginOrbitFaces

/-!
# The signed four-face balance, including opposite cancellations
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_orbit_faces_value (hp : 1<p) (hr : 1<r) (hs : 1<s) (hx : 0<x) (t : Nat) :
    (originOrbitFaces p r s x).factorization t =
      (H p r x).factorization t + (G p s x).factorization t +
      ((H p s (p*x)).factorization t+(G p r (p*x)).factorization t) := by
  have hv := origin_orbit_face_pos hp hr hs hx
  unfold originOrbitFaces at hv ⊢
  have hl := Nat.pos_of_mul_pos_right hv
  have hu := Nat.pos_of_mul_pos_left hv
  rw [origin_value_mul hl hu,
    origin_value_mul (Nat.pos_of_mul_pos_right hl) (Nat.pos_of_mul_pos_left hl),
    origin_value_mul (Nat.pos_of_mul_pos_right hu) (Nat.pos_of_mul_pos_left hu)]

def originOrbitBalance (p r s x : Nat) :=
  residual (originOrbitFaces p r s x) (originOrbitRebate p r s x)

theorem origin_orbit_balance_pos (hp : 1<p) (hr : 1<r) (hs : 1<s) (hx : 0<x) :
    0<originOrbitBalance p r s x :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (origin_orbit_face_pos hp hr hs hx)

theorem origin_orbit_balance_value (hp : 1<p) (hr : 1<r) (hs : 1<s) (hx : 0<x) (t : Nat) :
    (originOrbitBalance p r s x).factorization t =
      ((Q p (r*x)).factorization t + (Q p (p*(s*x))).factorization t) -
      ((Q p (s*x)).factorization t + (Q p (p*(r*x))).factorization t) := by
  have hp' := Nat.zero_lt_of_lt hp
  have hpx := Nat.mul_pos hp' hx
  have h₁ := origin_orbit_face_value hp hr hx t
  have h₂ := origin_orbit_face_value hp hs hx t
  have h₃ := origin_orbit_face_value hp hr hpx t
  have h₄ := origin_orbit_face_value hp hs hpx t
  rw [Nat.mul_left_comm r p x] at h₃
  rw [Nat.mul_left_comm s p x] at h₄
  change (residual (originOrbitFaces p r s x) (originOrbitFaces p s r x)).factorization t=_
  rw [joint_value_residual (origin_orbit_face_pos hp hr hs hx) (origin_orbit_face_pos hp hs hr hx),
    origin_orbit_faces_value hp hr hs hx,origin_orbit_faces_value hp hs hr hx]
  omega

theorem OriginOrbitMap.balance {f : Nat→Nat} (hf : OriginOrbitMap p z f) (hp : IsPrime p)
    (hz : 0<z) (hi : i∈originCaps p z) (hj : j∈originCaps p z) (hn : j≠i) (b : Nat) :
    originOrbitPart f j (originOrbit b p z i) ∣
      originOrbitBalance p (z/i) (z/j) (Nat.gcd i j) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hr := ((origin_caps_iff hz).mp hi).1.2
  have hs := ((origin_caps_iff hz).mp hj).1.2
  have hx := Nat.gcd_pos_of_pos_left j ((origin_caps_iff hz).mp hi).1.1.1
  obtain ⟨hx',hy',_⟩ := origin_orbit_delete hz hi hj hn
  apply origin_orbit_part_dvd
  intro t ht he
  have hm := hf.compare hp' hz hi t
  rw [he] at hm
  apply ((Nat.mem_primeFactors.mp ht).1.pow_dvd_iff_le_factorization
    (origin_orbit_balance_pos hp.large hr.large hs.large hx).ne').mpr
  rw [origin_orbit_balance_value hp.large hr.large hs.large hx,←hx',←hy']
  exact le_trans (joint_value_dvd (origin_orbit_pos hp' hz b i)
    (origin_outside_loss_pos hp' hz i) (residual_dvd ..) t) hm

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_faces_value
#print axioms A211384Rounding.origin_orbit_balance_pos
#print axioms A211384Rounding.origin_orbit_balance_value
#print axioms A211384Rounding.OriginOrbitMap.balance
