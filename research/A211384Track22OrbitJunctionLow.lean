import A211384Track22OrbitJunctionHalf

/-!
# A smaller unit step at one of two specified indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_junction_low (hq : IsPrime q) (hr : 3≤q) (he : q=2*j+1)
    (hl : d=3*j+2) (hs : a (2*d)=a (2*d-1)+1)
    (hu : Q 2 (3*j)≤Q 2 d) (hv : Q 3 q≤Q 3 (q-1))
    (hm : 3*a (3*j)<14*a (q-1)) :
    a d=a (3*j)+3 ∧ (a (d-1)=a (d-2)+1 ∨ a d=a (d-1)+1) := by
  obtain ⟨ha,hb,_,_,ht⟩ := orbit_junction_odd hl hs
  rw [show d-2=3*j by omega] at ht
  have hk := orbit_junction_two (by omega : 0<d)
  have hh := orbit_junction_margin hq hr (t:=3) (x:=3*j) (by omega : 2*d=3*q+1)
    (by omega) hs hu hv (k:=5) (b:=3) (by omega) (by omega) (by omega)
  have hg := gap (by omega : 3*j≤d-1)
  have hi := gap (by omega : d-1≤d)
  rw [show d-2=3*j by omega]
  omega

theorem orbit_junction_slow (hq : IsPrime q) (hr : 3≤q) (he : q=2*j+1)
    (hl : d=3*j+2) (hs : a (2*d)=a (2*d-1)+1)
    (hu : Q 2 (3*j)≤Q 2 d) (hv : Q 3 q≤Q 3 (q-1)) :
    8*a (q-1) ≤ 3*a (3*j) := by
  obtain ⟨ha,hb,_,_,ht⟩ := orbit_junction_odd hl hs
  rw [show d-2=3*j by omega] at ht
  have hk := orbit_junction_two (by omega : 0<d)
  apply Nat.le_of_not_lt
  intro hm
  have hh := orbit_junction_margin hq hr (t:=3) (x:=3*j) (by omega : 2*d=3*q+1)
    (by omega) hs hu hv (k:=3) (b:=3) (by omega) (by omega) (by omega)
  have hg := gap (by omega : 3*j≤d)
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_junction_low
#print axioms A211384Rounding.orbit_junction_slow
