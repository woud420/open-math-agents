import A211384Track22OrbitLayerTail

/-!
# Comparing two quotient changes at consecutive multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_junction_identity (hl : 2*d=t*q+1) (he : 2*x=t*(q-1)) (hs : a (2*d)=a (2*d-1)+1)
    (hu : Q 2 x≤Q 2 d) (hv : Q t q≤Q t (q-1)) :
    Q 2 d*(a d-a x) + (Q 2 d-Q 2 x)*a x +
      (Q t (q-1)-Q t q)*a (q-1) = Q t q*(a q-a (q-1))+1 := by
  have hi := Nat.mul_le_mul_left t (Nat.sub_le q 1)
  have hh := term_mono (by omega : x≤d)
  have hh' := term_mono (Nat.sub_le q 1)
  have hj : Q 2 x*a x=Q t (q-1)*a (q-1) := by rw [quot,quot,he]
  have hb : Q 2 d*a d=Q t q*a q+1 := by rw [quot,quot,hs,hl,Nat.add_sub_cancel]
  have hk := Nat.mul_le_mul_left (Q 2 d) hh
  have hk' := Nat.mul_le_mul_left (Q t q) hh'
  have hu' := Nat.mul_le_mul_right (a x) hu
  have hv' := Nat.mul_le_mul_right (a (q-1)) hv
  rw [Nat.mul_sub,Nat.sub_mul,Nat.sub_mul,Nat.mul_sub]
  omega

theorem orbit_junction_bound (hq : IsPrime q) (hr : 3≤q)
    (hl : 2*d=t*q+1) (he : 2*x=t*(q-1)) (hs : a (2*d)=a (2*d-1)+1)
    (hu : Q 2 x≤Q 2 d) (hv : Q t q≤Q t (q-1)) :
    Q 2 d*(a d-a x)+(Q 2 d-Q 2 x)*a x+(Q t (q-1)-Q t q)*a (q-1)=Q t q+1 := by
  rw [orbit_junction_identity hl he hs hu hv,prime_step hq hr,
    Nat.add_sub_cancel_left,Nat.mul_one]

end A211384Rounding
#print axioms A211384Rounding.orbit_junction_identity
#print axioms A211384Rounding.orbit_junction_bound
