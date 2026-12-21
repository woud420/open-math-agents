import A211384Track22OrbitArcInterior

/-!
# Uniform upper bounds at reflected multiples of four around the prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_arc_reflect (hd : 2*(x*y)+2*s=p*j+j) (ht : 2*s≤j) :
    p*j ≤ y*(2*x) ∧ y*(2*x) ≤ p*j+j := by
  rw [Nat.mul_left_comm y 2,Nat.mul_comm y x]
  omega

theorem orbit_arc_right (he : p=2*j+1) (hv : s<j) :
    2*((j+1+s)*(j-s))+2*(s*(s+1))=p*j+j := by
  rw [he,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,
    Nat.one_mul,Nat.one_mul,Nat.mul_succ,Nat.mul_assoc 2 j j]
  have ht := Nat.mul_le_mul_left j (Nat.le_of_lt hv)
  have hu := Nat.mul_le_mul_left s (Nat.le_of_lt hv)
  rw [Nat.mul_comm s j] at hu ⊢
  omega

theorem Prior.orbit_arc_mirror (h : Prior (p*p)) (hp : IsPrime p) (hj : 1<j)
    (he : p=2*j+1) (hs : a (p*p)=a (p*p-1)+1)
    (hw : a (p*(p-1))+a p=a (p*p)) (hu : Q 2 (p*j)=Q 2 (p*j+j))
    (hv : s<j) (ht : 2*(s*(s+1)) ≤ j) :
    (2∣j+1+s → Q 2 (2*(j+1+s))≤Q 2 j) ∧ (2∣j-s → Q 2 (2*(j-s))≤Q 2 j) := by
  have hr := orbit_arc_right he hv
  have hl := orbit_arc_reflect (x:=j+1+s) (y:=j-s) hr ht
  have hr' := orbit_arc_reflect (x:=j-s) (y:=j+1+s) (p:=p) (by rwa [Nat.mul_comm (j-s)]) ht
  constructor
  · intro ho
    exact h.orbit_arc_project hp hj he hs hw hu (by omega) (by omega) hl.1 hl.2
  intro ho
  exact h.orbit_arc_project hp hj he hs hw hu (by omega) (by omega) hr'.1 hr'.2

end A211384Rounding
#print axioms A211384Rounding.orbit_arc_reflect
#print axioms A211384Rounding.orbit_arc_right
#print axioms A211384Rounding.Prior.orbit_arc_mirror
