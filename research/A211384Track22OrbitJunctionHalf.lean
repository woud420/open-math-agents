import A211384Track22OrbitJunctionTriple

/-!
# A unit step after three times a prime when the half interval grows slowly
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_junction_two (hx : 0<x) : 2≤Q 2 x := by
  have hu := q_pos (by decide : 0<2) hx
  have hi := gap (by omega : x≤2*x)
  by_cases he : Q 2 x=1
  · rw [←quot 2 x,he,Nat.one_mul] at hi
    omega
  omega

theorem orbit_junction_half (hq : IsPrime q) (hr : 3≤q) (he : q=2*j+1)
    (hl : d=3*j+2) (hs : a (2*d)=a (2*d-1)+1)
    (hu : Q 2 (3*j)≤Q 2 d) (hv : Q 3 q≤Q 3 (q-1))
    (hm : 2*a (3*j)<9*a (q-1)) :
    a d=a (3*j)+3 ∧ (a (d-1)=a (3*j)+1 ∨
      (a (d-1)=a (3*j)+2 ∧ a d=a (d-1)+1)) := by
  obtain ⟨ha,hb,_,_,ht⟩ := orbit_junction_odd hl hs
  rw [show d-2=3*j by omega] at ht
  have hk := orbit_junction_two (by omega : 0<d)
  have hh := orbit_junction_margin hq hr (t:=3) (x:=3*j) (by omega : 2*d=3*q+1)
    (by omega) hs hu hv (k:=5) (Nat.le_refl 2) hk (by omega)
  have hg := gap (by omega : 3*j≤d-1)
  have hi := gap (by omega : d-1≤d)
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_junction_two
#print axioms A211384Rounding.orbit_junction_half
