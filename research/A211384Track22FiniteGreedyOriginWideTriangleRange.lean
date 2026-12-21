import A211384Track22FiniteGreedyOriginWideTriangleEven

/-!
# Twins for all sufficiently large primes at two short ratios
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_triangle_at_even (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hr : r∈z.primeFactors) (ht : s∈z.primeFactors)
    (hl : r<s) (hm : s<p) (hc : p≤z/(r*s)) (hu : 0<u) (hv : 0<v) (hw : 0<w) (ho : ¬2∣u) (ht' : 2∣w)
    (hl' : (u*w+1)*v≤p) (h₁ : p<u*r) (h₂ : p<v*s) (h₃ : p*p<w*(r*s))
    (hb : 36*(Nat.lcmUpto b^((p*p*(z/(r*s))).log2+2))^3≤a (z-1)) :
    OriginTriangleAt p z r s b := by
  have hr' := joint_orbit_factor hr
  have hs' := joint_orbit_factor ht
  obtain ⟨x,hx⟩ := (hr'.coprime hs' hl.ne).mul_dvd_of_dvd_of_dvd hr'.dvd hs'.dvd
  subst z
  have hp := h.pair.left
  have hr' := hr'.prime
  have hs' := hs'.prime
  have ht₀ := Nat.mul_pos (Nat.zero_lt_of_lt hr'.large) (Nat.zero_lt_of_lt hs'.large)
  rw [Nat.mul_div_cancel_left _ ht₀] at hc hb
  have ha := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at ha
  have h₀ := h.origin_triangle_even hc hu hv hw ho ht' hl' h₁ h₂ h₃
  have h₁ : a (r*s*x)<originTriangle p r s x*a (r*s*x-1)^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a (p*(r*s*x)))
    exact lt_of_lt_of_le (h.origin_triangle (by omega) hm.le)
      (le_trans (Nat.mul_le_mul_left _ h₀) (le_of_eq (by ac_rfl)))
  have h₂ := lt_trans ha (Nat.mul_lt_mul_of_pos_left h₁ (by decide : 0<36))
  rw [Nat.pow_succ _ 2,Nat.mul_comm _ (a (r*s*x-1)),←Nat.mul_assoc 36] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_right h₂
  refine ⟨x,rfl,origin_triangle_meet hp hr' hs' hl hm (by have := hp.large;omega) ?_⟩
  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hb h₃)


theorem Peak.origin_triangle_range (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hr : r∈z.primeFactors) (ht : s∈z.primeFactors)
    (hl : r<s) (hm : s<p) (hc : p≤z/(r*s)) (hp : 26≤p)
    (hu : p<3*r) (hv : p<2*s) (hw : p*p<4*(r*s))
    (hb : 36*(Nat.lcmUpto b^((p*p*(z/(r*s))).log2+2))^3≤a (z-1)) :
    OriginTriangleAt p z r s b :=
  h.origin_triangle_at_even hz hs hf hh hr ht hl hm hc
    (by decide : 0<3) (by decide : 0<2) (by decide : 0<4)
    (by decide) (by decide) hp hu hv hw hb

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_triangle_at_even
#print axioms A211384Rounding.Peak.origin_triangle_range
