import A211384Track22OrbitJunctionPin

/-!
# A comparison-free divisibility condition at a unit step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_seam_dvd (hx : x ≤ d) (hl : 2*d = t*q+1) (hs : a (2*d)=a (2*d-1)+1)
    (ha : a q = a y+1) (hb : b ∣ a x) (hc : b ∣ a y) :
    Q 2 d*(a d-a x)%b = (Q t q+1)%b := by
  have hh : Q 2 d*(a d-a x)+Q 2 d*a x = Q t q+1+Q t q*a y := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (term_mono hx),quot,hs,hl,Nat.add_sub_cancel,
      ←quot t q,ha,Nat.mul_succ]
    omega
  have hm := congrArg (fun z => z%b) hh
  change (_+_)%b=(_+_)%b at hm
  rwa [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hb _),
    Nat.add_zero,Nat.mod_mod,Nat.add_mod (Q t q+1),
    Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hc _),Nat.add_zero,Nat.mod_mod] at hm

theorem orbit_seam_exact (hx : x ≤ d) (hl : 2*d = t*q+1) (hs : a (2*d)=a (2*d-1)+1)
    (ha : a q = a y+1) (hb : b ∣ a x) (hc : b ∣ a y)
    (hf : Q 2 d*(a d-a x) < Q t q+1+b)
    (hg : Q t q+1 < Q 2 d*(a d-a x)+b) :
    Q 2 d*(a d-a x)=Q t q+1 := by
  have hm := orbit_seam_dvd hx hl hs ha hb hc
  let u := Q 2 d*(a d-a x)
  let v := Q t q+1
  have hu := Nat.mod_add_div u b
  have hv := Nat.mod_add_div v b
  change u%b=v%b at hm
  change u<v+b at hf
  change v<u+b at hg
  change u=v
  rcases Nat.lt_trichotomy (u/b) (v/b) with h|h|h
  · have := Nat.mul_le_mul_left b h
    rw [Nat.mul_succ] at this
    omega
  · rw [h] at hu
    omega
  have := Nat.mul_le_mul_left b h
  rw [Nat.mul_succ] at this
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_seam_dvd
#print axioms A211384Rounding.orbit_seam_exact
