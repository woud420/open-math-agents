import A211384Track22OrbitJunctionRatio

/-!
# One earlier doubling quotient and one half interval determine both endpoints
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_junction_recover (hj : 0<j) (hq : IsPrime q) (hr : 3≤q)
    (he : q=2*j+1) (hl : d=3*j+2) (hs : a (2*d)=a (2*d-1)+1)
    (hu : Q 2 (3*j)≤Q 2 d) (hv : Q 3 q≤Q 3 (q-1))
    (hm : Q 3 (q-1)≤a (q-1)) :
    Q 2 (3*j)=Q 2 d ∧ Q 3 q=Q 3 (2*j) ∧
      Q 2 d*(a d-a (3*j))=Q 3 q+1 ∧
      ∃ w, 0<w ∧ Q 2 j=w*Q 2 d ∧ Q 3 j=w*Q 3 q ∧
        a (3*j)+w*a j=(a d-a (3*j))*a (2*j) := by
  obtain ⟨h₀,h₁,h₂⟩ := orbit_junction_flat hq hr (t:=3) (x:=3*j)
    (by omega : 2*d=3*q+1) (by omega) hs hu hv (by omega) hm
  rw [show q-1=2*j by omega] at h₁
  obtain ⟨w,hw,h₃,h₄⟩ := orbit_junction_ratio hj hl
    (by rw [hs, show 2*d-1=3*q by omega]) h₀ h₁.symm (by decide)
  refine ⟨h₀,h₁,h₂,w,hw,h₃,h₄,?_⟩
  calc
    _ = w*(Q 3 q+1)*a j := by
      rw [Nat.mul_succ,Nat.add_mul,←h₄,quot]
    _ = _ := by
      rw [←h₂,←Nat.mul_assoc w,←h₃,Nat.mul_comm (Q 2 j),Nat.mul_assoc,quot]

end A211384Rounding
#print axioms A211384Rounding.orbit_junction_recover
