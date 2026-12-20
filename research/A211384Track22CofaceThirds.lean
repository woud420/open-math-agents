import A211384Track22CofaceSurge
import A211384Track22TriShift

/-!
# Moving two arbitrary prime deletions to the tripled base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem pair_thirds (hr : IsPrime r) (hs : 1<s) :
    ∃ u v, 0<u ∧ 0<v ∧ ¬2∣u ∧ r≤u*3 ∧ s≤v*3 ∧ u*(v*3)<r*s := by
  have hr' := hr.large
  have he : r≠4 := by
    rintro rfl
    have := hr.factors 2 (by decide)
    omega
  let u := 2*((r+2)/6)+1
  let v := (s+2)/3
  have hu : 5*u≤3*r := by unfold u;omega
  have hv : 2*v≤s := by unfold v;omega
  refine ⟨u,v,by omega,by omega,by unfold u;omega,by unfold u;omega,by unfold v;omega,?_⟩
  have hh := Nat.mul_le_mul hu hv
  rw [Nat.mul_mul_mul_comm,Nat.mul_assoc 3] at hh
  have hp := Nat.mul_pos (by omega : 0<r) (by omega : 0<s)
  rw [←Nat.mul_assoc]
  omega

theorem Prior.pair_thirds (h : Prior n) (hr : IsPrime r) (hs : 1<s) (hx : 0<x)
    (hn : r*(s*x)≤n) : L r s x*G r s x≤a (r*(s*x)-1)*Q 3 x := by
  obtain ⟨u,v,hu,hv,ho,hi,hj,hl⟩ := A211384Rounding.pair_thirds hr hs
  have hv' := h.face_shift hn hu hv (.inl ho) (show 1<3*x by omega)
    (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right x hi)
    (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right x hj)
    (by rw [←Nat.mul_assoc v,←Nat.mul_assoc u,←Nat.mul_assoc r]
        exact Nat.mul_lt_mul_of_pos_right hl hx)
  apply Nat.le_of_mul_le_mul_right _ (positive hx)
  have he : G r s x*a x=Nat.gcd (a (r*x)) (a (s*x)) := by
    rw [G,←Nat.gcd_mul_right,quot,quot]
  rw [Nat.mul_assoc,he,L,Nat.mul_comm (Nat.lcm ..),Nat.gcd_mul_lcm,Nat.mul_assoc,quot]
  exact hv'

end A211384Rounding
#print axioms A211384Rounding.pair_thirds
#print axioms A211384Rounding.Prior.pair_thirds
