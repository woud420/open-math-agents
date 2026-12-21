import A211384Track22OrbitArcInherit

/-!
# An exact product and divisibility at an odd scale
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_arc_stair (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hu : Q d (p*x)=Q d ((p+1)*x)) (ho : ¬2∣d) :
    Q x p ≤ Q x (d*p) ∧ Q d x*a x=a (p-1) ∧ a d*a x ∣ a (p-1) ∧
    a (d*p)*a x = a p*a (p-1) := by
  obtain ⟨_,h₀,h₁,_⟩ := h.orbit_arc_odd_three hp hd hx he hs hw hu ho
  have hi := lt_index hd (by omega : 0<x)
  have h₂ : x*(d*p)<p*p := by
    rw [Nat.mul_left_comm x d,←Nat.mul_assoc,he]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have ht : Q d x*a x=a (p-1) := by rw [quot,he]
  refine ⟨h.row (by omega) (by omega) hp.large (.inr ho) h₂,ht,
    by rw [←ht];exact Nat.mul_dvd_mul_right h₁ _,?_⟩
  rw [←quot d p,h₀,Nat.mul_comm (Q d x),Nat.mul_assoc,ht]

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_arc_stair
