import A211384Track22OrbitArcGrid

/-!
# Low doubling at every earlier base with an odd multiple in the window
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_arc_odd (h : Prior (p*p)) (hp : IsPrime p) (hj : 1<j)
    (he : p=2*j+1) (hs : a (p*p)=a (p*p-1)+1)
    (hw : a (p*(p-1))+a p=a (p*p)) (hu : Q 2 (p*j)=Q 2 (p*j+j))
    (hx : 1<x) (hv : 2*x≤j) :
    Q 2 x ≤ Q 2 j := by
  have hi := lt_index hp.large (by omega : 0<j)
  obtain ⟨u,_,ho,hl,hr⟩ := odd_above (by omega : 0<x) (by omega : 0<p*j)
  exact h.orbit_arc_project hp hj he hs hw hu hx ho hl (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_arc_odd
