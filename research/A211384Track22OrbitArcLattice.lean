import A211384Track22OrbitArcList

/-!
# The predecessor quotient and its successor agree on every complementary subfactor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_arc_lattice (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hu : Q d (p*x)=Q d ((p+1)*x)) (ho : ¬2∣d)
    (ht : d=r*t) (hr : 1<r) :
    Q p (t*x)=Q p x ∧ Q (p+1) (t*x)=Q p x+1 ∧
    Q t x*a x ∣ a (p-1) ∧ Q r (t*x)=Q r x := by
  have h₀ := Nat.pos_of_mul_pos_left (by omega : 0<r*t)
  have h₁ := Nat.le_mul_of_pos_left x h₀
  have h₂ : r*(t*x)=p-1 := by rw [←Nat.mul_assoc,←ht,he]
  have hr' : ¬2∣r := fun hh => ho (by rw [ht];exact Nat.dvd_mul_right_of_dvd hh _)
  obtain ⟨ha,_,hb⟩ := h.orbit_arc_inherit hp hd hx he hs hw hu ht hr hr'
  have hc := (h.orbit_arc_row hp hr (by omega) h₂ hs hw ha).2.2
  have hg := (h.orbit_arc_row hp hd hx he hs hw hu).2.2
  have hf : Q p (t*x)=Q p x := hc.symm.trans hg
  refine ⟨hf,?_,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_right (positive (by omega : 0<t*x))
    rw [quot,hb,←hf,Nat.succ_mul,quot]
  · rw [quot,←h₂]
    exact divides (Nat.dvd_mul_left ..)
  rw [←(h.orbit_arc_odd_three hp hr (by omega) h₂ hs hw ha hr').2.1,
    (h.orbit_arc_base hp hd hx he hs hw hu ho hr ⟨t,ht⟩).1]

theorem Prior.orbit_arc_pair (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hu : Q d (p*x)=Q d ((p+1)*x)) (ho : ¬2∣d)
    (ht : d=r*t) (hr : 1<r) (ht' : 1<t) :
    Q r p*Q t p*a x=a (p-1) ∧
    Q r p*Q t p=Q d p ∧ a (r*p)*a (t*p)=a (d*p)*a p := by
  have ha := (h.orbit_arc_lattice hp hd hx he hs hw hu ho ht hr).2.2.2
  have hb := (h.orbit_arc_base hp hd hx he hs hw hu ho hr ⟨t,ht⟩).1
  have hc := (h.orbit_arc_base hp hd hx he hs hw hu ho ht' ⟨r,by rw [Nat.mul_comm,←ht]⟩).1
  have hf := (h.orbit_arc_odd_three hp hd hx he hs hw hu ho).2.1
  have hh : Q r p*Q t p=Q d p := by
    rw [hb,hc,hf,ht,q_mul (by omega : 0<t) (by omega),ha]
  refine ⟨by rw [hh,hf,quot,he],hh,?_⟩
  rw [←quot r p,←quot t p,←quot d p,←hh]
  ac_rfl

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_arc_lattice
#print axioms A211384Rounding.Prior.orbit_arc_pair
