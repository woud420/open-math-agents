import A211384Track22OrbitArcFactor

/-!
# Three equal quotients forced by any odd divisor with equal endpoints
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_arc_row (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hu : Q d (p*x)=Q d ((p+1)*x)) :
    Q d (p*x)=Q d x ∧ a ((p+1)*x)=a (p*x)+a x ∧ Q p (p-1)=Q p x := by
  have hv := orbit_arc_divisor hp hd hx he hs hw hu
  have hi := lt_index hd (by omega : 0<x)
  have ho := odd_prime_not_even hp (by omega)
  have hb := h.row (by omega : 0<d) (by omega : 0<p) hx (.inr ho)
    (by rw [Nat.mul_left_comm,he];exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have hk := Nat.le_antisymm (Nat.le_of_dvd (q_pos (by omega) (by omega)) hv) hb
  have hh := (orbit_arc_factor hp hd hx he hs hw).2.2
  rw [←hu,hk,Nat.sub_self,Nat.zero_mul,Nat.zero_add] at hh
  have := Nat.eq_of_mul_eq_mul_left (q_pos (by omega : 0<d) (by omega : 0<x)) hh
  have ha := positive (by omega : 0<x)
  refine ⟨hk,by omega,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (positive (by omega : 0<x))
  apply Nat.eq_of_mul_eq_mul_left (q_pos (by omega : 0<d) (by omega : 0<x))
  rw [Nat.mul_left_comm,quot,he,quot,quot,←hk,quot,Nat.mul_left_comm d p,he]

theorem Prior.orbit_arc_odd_three (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hu : Q d (p*x)=Q d ((p+1)*x)) (ho : ¬2∣d) :
    Q d (p-1)=Q d x ∧ Q d p=Q d x ∧ a d ∣ Q d x ∧
      a (d*p)=a (d*(p-1))+Q d x := by
  have hi := lt_index hd (by omega : 0<x)
  have hd' : d<p := by have := Nat.le_mul_of_pos_right d (by omega : 0<x);omega
  have hl := Nat.mul_lt_mul_of_pos_right hd' (by omega : 0<p)
  have hh := h.row (by omega : 0<d) (by omega : 0<d) hx (.inl ho)
    (by rw [he];exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left d (Nat.sub_le p 1)) hl)
  rw [he] at hh
  have hg := h.row (by omega : 0<d) (by omega : 0<x) hp.large (.inl ho)
    (by rw [Nat.mul_comm x p,Nat.mul_left_comm,he];exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  rw [Nat.mul_comm x p,(h.orbit_arc_row hp hd hx he hs hw hu).1] at hg
  have ha := Nat.le_mul_of_pos_right (Q d x) (positive (by omega : 0<x))
  rw [quot,he] at ha
  have ht := prime_step hp (by omega)
  have hi' := gap (Nat.mul_le_mul_left d (Nat.sub_le p 1))
  have hk : Q d (p-1) ≤ Q d p := by
    apply Nat.le_of_not_lt
    intro hf
    have := Nat.mul_le_mul_right (a (p-1)) hf
    rw [Nat.succ_mul,quot] at this
    rw [←quot d p,ht,Nat.mul_succ] at hi'
    have hd'' := Nat.mul_lt_mul_of_pos_left (by omega : p-1<p) (by omega : 0<d)
    omega
  have hf : Q d p=Q d x := by omega
  have hv := orbit_mesh_left hp (by omega) (show d∣p-1 from ⟨x,he.symm⟩)
  refine ⟨by omega,hf,by rwa [←hf],?_⟩
  rw [←quot d p,←quot d (p-1),ht,Nat.mul_succ,hf,show Q d (p-1)=Q d x by omega]

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_arc_row
#print axioms A211384Rounding.Prior.orbit_arc_odd_three
