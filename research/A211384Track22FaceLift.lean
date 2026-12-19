import A211384Track22FaceMod

/-!
# Propagating exact quotient equalities to both sides of a decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem Face.tie (hf : Face r s x) (h : Prior n) (hr : IsPrime r)
    (hs : IsPrime s) (hi : r≠s) (hx : 1<x) (hn : r*(s*x)<n) :
    G r s x=1 ∧ H r s x=1 ∧ Q r (s*x)=Q r x ∧ Q s (r*x)=Q s x := by
  have hr' := hr.large
  have hs' := hs.large
  have h₁ : H r s x=1 := by
    rw [H,Nat.mul_assoc,hf,Nat.div_self (pair_pos (by omega) (by omega) (by omega))]
  have h₂ := h.delete_upper hr hs hx hi (by rwa [Nat.mul_assoc])
  have h₃ : 0<G r s x := Nat.gcd_pos_of_pos_left _ (q_pos (by omega) (by omega))
  have hg : G r s x=1 := by omega
  have ht : Q r (s*x)=Q r x := by
    rw [←delete_quot hr' hs' hx,h₁,Nat.mul_one,deleted,residual,←G,hg,Nat.div_one]
  refine ⟨hg,h₁,ht,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (q_pos (by omega : 0<r) (by omega : 0<x))
  rw [ratio_swap (by omega : 0<x),ht,Nat.mul_comm]

theorem Face.lift (hf : Face r s x) (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x) (hc : ¬ThreeDistinct (r*(s*x))) (hi : r≠s)
    (hm : a (p*(r*(s*x)))=modulus (p*(r*(s*x)))) : Face r s (p*x) := by
  rw [face_mod hp hr hs hx hc hi hf,Nat.mul_left_comm p r,Nat.mul_left_comm p s] at hm
  exact hm

theorem Face.lift_eq (hf : Face r s x) (h : Prior n) (hp : IsPrime p)
    (hr : IsPrime r) (hs : IsPrime s) (hx : 1<x) (hc : ¬ThreeDistinct (r*(s*x)))
    (hi : r≠s) (hn : p*(r*(s*x))<n)
    (hm : a (p*(r*(s*x)))=modulus (p*(r*(s*x)))) :
    G r s (p*x)=1 ∧ H r s (p*x)=1 ∧
      Q r (s*(p*x))=Q r (p*x) ∧ Q s (r*(p*x))=Q s (p*x) := by
  have hp' := hp.large
  exact (hf.lift hp hr hs (by omega) hc hi hm).tie h hr hs hi
    (Nat.lt_trans hx (lt_index hp' (by omega)))
    (by rwa [Nat.mul_left_comm s p,Nat.mul_left_comm r p])

end A211384Rounding
#print axioms A211384Rounding.Face.tie
#print axioms A211384Rounding.Face.lift
#print axioms A211384Rounding.Face.lift_eq
