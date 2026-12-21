import A211384Track22OrbitJunctionScale

/-!
# A strict change at either end costs an entire earlier term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_junction_rise (hq : IsPrime q) (hr : 3≤q)
    (hl : 2*d=t*q+1) (he : 2*x=t*(q-1)) (hs : a (2*d)=a (2*d-1)+1)
    (hu : Q 2 x≤Q 2 d) (hv : Q t q≤Q t (q-1)) :
    (Q 2 x<Q 2 d → a x<Q t (q-1) ∧ a (q-1)<Q 2 x) ∧
    (Q t q<Q t (q-1) → a (q-1)<Q t (q-1)) := by
  have hi := orbit_junction_bound hq hr hl he hs hu hv
  have hq' := Nat.mul_le_mul_left t (Nat.sub_le q 1)
  have hj : x<d := by omega
  have hg := gap (Nat.le_of_lt hj)
  have hx : 0<x := by
    have ht := Nat.pos_of_mul_pos_right (by omega : 0<t*q)
    have := Nat.mul_pos ht (by omega : 0<q-1)
    omega
  have hb := q_pos (by decide : 0<2) hx
  have hw := Nat.le_mul_of_pos_right (Q 2 d) (by omega : 0<a d-a x)
  constructor
  · intro hm
    have hz := Nat.le_mul_of_pos_left (a x) (by omega : 0<Q 2 d-Q 2 x)
    have hh : a x<Q t (q-1) := by omega
    refine ⟨hh,?_⟩
    have hn := Nat.mul_lt_mul_of_pos_right hh (positive (by omega : 0<q-1))
    rw [quot,←he,←quot 2 x,Nat.mul_comm (a x)] at hn
    exact Nat.lt_of_mul_lt_mul_right hn
  intro hm
  have hz := Nat.le_mul_of_pos_left (a (q-1)) (by omega : 0<Q t (q-1)-Q t q)
  omega

theorem orbit_junction_flat (hq : IsPrime q) (hr : 3≤q)
    (hl : 2*d=t*q+1) (he : 2*x=t*(q-1)) (hs : a (2*d)=a (2*d-1)+1)
    (hu : Q 2 x≤Q 2 d) (hv : Q t q≤Q t (q-1))
    (ht : q-1≤x) (hm : Q t (q-1)≤a (q-1)) :
    Q 2 x=Q 2 d ∧ Q t q=Q t (q-1) ∧ Q 2 d*(a d-a x)=Q t q+1 := by
  have hh := orbit_junction_rise hq hr hl he hs hu hv
  have hx := term_mono ht
  have hf : Q 2 x=Q 2 d := Nat.le_antisymm hu (Nat.le_of_not_lt fun h =>
    Nat.not_le_of_gt (hh.1 h).1 (Nat.le_trans hm hx))
  have hg : Q t q=Q t (q-1) := Nat.le_antisymm hv (Nat.le_of_not_lt fun h =>
    Nat.not_le_of_gt (hh.2 h) hm)
  have hi := orbit_junction_bound hq hr hl he hs hu hv
  rw [←hf,←hg,Nat.sub_self,Nat.sub_self,Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.add_zero] at hi
  exact ⟨hf,hg,by rw [←hf];exact hi⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_junction_rise
#print axioms A211384Rounding.orbit_junction_flat
