import A211384Track22OrbitArcLinear

/-!
# An odd flat scale forces a product of prime term powers in the predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_arc_base (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hu : Q d (p*x)=Q d ((p+1)*x)) (ho : ¬2∣d) (hr : 1<r) (hd' : r∣d) :
    Q r p=Q r x ∧ a r ∣ Q r x ∧ Q r (p-1)=Q r x := by
  have hi := lt_index hd (by omega : 0<x)
  have hv := Nat.le_mul_of_pos_right d (by omega : 0<x)
  have hn : d*(d*x)<p*p := by
    rw [he]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left d (Nat.sub_le p 1))
      (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  obtain ⟨t,ht⟩ := hd'
  have hm := (h.orbit_arc_odd_three hp hd hx he hs hw hu ho).1
  rw [←he] at hm
  have hb := (orbit_arc_power_step ho hd hx h hn hm ht hr).2
  have hro : ¬2∣r := fun hh => ho (by rw [ht];exact Nat.dvd_mul_right_of_dvd hh _)
  have h₀ := (h.orbit_arc_inherit hp hd hx he hs hw hu ht hr hro).1
  have h₁ : r*(t*x)=p-1 := by rw [←Nat.mul_assoc,←ht,he]
  have h₂ := Nat.le_mul_of_pos_left x (Nat.pos_of_mul_pos_left (by omega : 0<r*t))
  obtain ⟨ha,hc,hg,_⟩ := h.orbit_arc_odd_three hp hr (by omega) h₁ hs hw h₀ hro
  rw [hb] at ha hc hg
  exact ⟨hc,hg,ha⟩

theorem Prior.orbit_arc_prime_power (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hu : Q d (p*x)=Q d ((p+1)*x)) (ho : ¬2∣d) (hr : 1<r) (hk : r^k∣d) :
    Q (r^k) x=Q r x^k ∧ a r^k*a x ∣ a (p-1) := by
  have hi := lt_index hd (by omega : 0<x)
  have hv := Nat.le_mul_of_pos_right d (by omega : 0<x)
  have hn : d*(d*x)<p*p := by
    rw [he]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left d (Nat.sub_le p 1))
      (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  have hm := (h.orbit_arc_odd_three hp hd hx he hs hw hu ho).1
  rw [←he] at hm
  have hh := orbit_arc_power ho hd hx h hn hm hr hk
  refine ⟨hh,?_⟩
  by_cases hk' : k=0
  · rw [hk',Nat.pow_zero,Nat.one_mul,←he];exact divides (Nat.dvd_mul_left ..)
  have hr' : r∣d := Nat.dvd_trans (by
    rw [show k=(k-1)+1 by omega,Nat.pow_succ']
    exact Nat.dvd_mul_right .. : r∣r^k) hk
  have ha := (h.orbit_arc_base hp hd hx he hs hw hu ho hr hr').2.1
  have hc := divides (Nat.mul_dvd_mul_right hk x)
  rw [←quot (r^k) x,hh,he] at hc
  obtain ⟨l,hl⟩ := ha
  rw [hl,Nat.mul_pow,Nat.mul_right_comm (a r^k)] at hc
  exact Nat.dvd_trans (Nat.dvd_mul_right ..) hc

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_arc_base
#print axioms A211384Rounding.Prior.orbit_arc_prime_power
