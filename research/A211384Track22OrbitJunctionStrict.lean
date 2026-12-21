import A211384Track22OrbitJunctionRecover
import A211384Track22Strict

/-!
# A common quotient forces a nonincrease at the lower product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_junction_weak (hj : 0<j) (hq : IsPrime q) (hr : 3≤q)
    (he : q=2*j+1) (hl : d=3*j+2) (hs : a (2*d)=a (2*d-1)+1)
    (hu : Q 2 (3*j)≤Q 2 d) (hv : Q 3 q≤Q 3 (q-1))
    (hm : Q 3 (q-1)≤a (q-1)) :
    Q 2 (3*j)≤Q 2 j ∧ Q 3 (2*j)≤Q 3 j := by
  obtain ⟨h₀,h₁,_,w,hw,h₃,h₄,_⟩ :=
    orbit_junction_recover hj hq hr he hl hs hu hv hm
  rw [h₀,←h₁,h₃,h₄]
  exact ⟨Nat.le_mul_of_pos_left _ hw,Nat.le_mul_of_pos_left _ hw⟩

theorem StrictBefore.orbit_junction (h : StrictBefore (2*d)) (hj : 3≤j)
    (hq : IsPrime q) (he : q=2*j+1) (hl : d=3*j+2)
    (hs : a (2*d)=a (2*d-1)+1) (hu : Q 2 (3*j)≤Q 2 d)
    (hv : Q 3 q≤Q 3 (q-1)) :
    a (q-1)*a (q-1)<a (3*(q-1)) := by
  apply Nat.lt_of_not_ge
  intro hh
  have hm : Q 3 (q-1)≤a (q-1) :=
    Nat.le_of_mul_le_mul_right (by rw [quot];exact hh) (positive (by omega))
  have ht := orbit_junction_weak (by omega) hq (by omega) he hl hs hu hv hm
  exact Nat.not_le_of_gt (h 2 3 j ⟨twoPrime,threePrime,.inr (by decide)⟩
    (by omega) (by omega) (by omega)) ht.1

end A211384Rounding
#print axioms A211384Rounding.orbit_junction_weak
#print axioms A211384Rounding.StrictBefore.orbit_junction
