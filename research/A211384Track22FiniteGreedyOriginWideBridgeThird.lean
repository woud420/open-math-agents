import A211384Track22FiniteGreedyOriginWideBridgeStrong

/-!
# A square-root amplification for prime divisors between a quarter and a third
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_triangle_third (hp : 325≤p) (hr : p<5*r) (hs : p<5*s)
    (hv : p*p<13*(r*s)) : OriginTriangleFit p r s :=
  ⟨5,5,13,by decide,by decide,by decide,.inl (by decide),.inl (by decide),hp,hr,hs,hv⟩

theorem origin_triangle_fourth (hp : 400≤p) (hr : p<4*r) (hs : p<4*s) :
    OriginTriangleFit p r s := by
  refine ⟨5,5,16,by decide,by decide,by decide,.inl (by decide),.inl (by decide),
    hp,by omega,by omega,?_⟩
  exact lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt hr hs) (by ring)

theorem Peak.origin_bridge_third (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hr : r∈z.primeFactors) (ht : s∈z.primeFactors)
    (hl : r<s) (hm : 3*s≤p) (hc : p≤z/(r*s))
    (hi : 0< i) (hp : 24*(i*i)≤p) (he : OriginTriangleFit p r s)
    (hb : 4*(Nat.lcmUpto b^((p*p*(z/(r*s))).log2+2))^3≤a (z-1)^(2*i+1)) :
    OriginTriangleAt p z r s b := by
  have hr' := joint_orbit_factor hr
  have hs' := joint_orbit_factor ht
  obtain ⟨x,hx⟩ := (hr'.coprime hs' hl.ne).mul_dvd_of_dvd_of_dvd hr'.dvd hs'.dvd
  subst z
  have hp' := h.pair.left
  have hr' := hr'.prime
  have hs' := hs'.prime
  have ht' := Nat.mul_pos (Nat.zero_lt_of_lt hr'.large) (Nat.zero_lt_of_lt hs'.large)
  rw [Nat.mul_div_cancel_left _ ht'] at hc hb
  have h₁ := h.origin_bridge_strong hz hs hf hh hr'.large hl hm hi hp hc he
  exact ⟨x,rfl,origin_triangle_meet hp' hr' hs' hl (by have := hs'.large;omega)
    (by have := hp'.large;omega) (Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hb h₁))⟩

end A211384Rounding
#print axioms A211384Rounding.origin_triangle_third
#print axioms A211384Rounding.origin_triangle_fourth
#print axioms A211384Rounding.Peak.origin_bridge_third
