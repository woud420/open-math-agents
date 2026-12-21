import A211384Track22FiniteGreedyOriginWideTriangleRange

/-!
# A mandatory collision at every repeated peak below thirty-seven with at most seven prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_triangle_low (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (he : ¬EightFactors z) (hp : p<37)
    (hb : 36*(Nat.lcmUpto b^((p*p*z).log2+2))^3≤a (z-1)) :
    ∃ q r s t u v w,OriginSept z q r s t u v w ∧ 11≤q ∧ s<p ∧
      OriginTriangleAt p z r s b := by
  obtain ⟨q,r,s,t,u,v,w,o,hq,hr,hp',_⟩ := h.origin_wide_second hz hs hf hh he
  have hh' := h.origin_wide_bound hz hs hf hh he
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := joint_orbit_primes (joint_orbit_factor o.fr).prime (by omega)
  have h₄ := joint_orbit_primes (joint_orbit_factor o.fs).prime (by omega)
  have h₅ := joint_orbit_primes h.pair.left (by omega)
  have h₆ : s<p := Nat.lt_of_not_ge fun hs'=>Nat.not_lt_of_ge
    (o.triangle_three (by omega) hq hp' hs') hh'
  refine ⟨q,r,s,t,u,v,w,o,hq,h₆,?_⟩
  have hc : p≤z/(r*s) := by
    have h₇ := ((h.origin_eleven_repeated hz hs hf hh).resolve_left he).1.minimum
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega : 0<r) (by omega : 0<s))).mpr
    have := Nat.mul_le_mul (show p≤31 by omega)
      (Nat.mul_le_mul (show r≤31 by omega) (show s≤31 by omega))
    omega
  have hb' : 36*(Nat.lcmUpto b^((p*p*(z/(r*s))).log2+2))^3≤a (z-1) := by
    apply le_trans _ hb
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    apply Nat.pow_le_pow_right (Nat.lcmUpto_pos _)
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.add_le_add_right (Nat.log_mono_right
      (Nat.mul_le_mul_left _ (Nat.div_le_self ..))) _
  rcases origin_triangle_small (by omega : p=23 ∨ p=29 ∨ p=31)
    (by omega : 13≤r) (by omega : 17≤s) with ha|⟨rfl,_⟩
  · exact h.origin_triangle_at hz hs hf hh o.fr o.fs o.hs h₆ hc ha hb'
  apply h.origin_triangle_range hz hs hf hh o.fr o.fs o.hs h₆ hc (by omega)
    (by omega) (by omega) _ hb'
  have := Nat.mul_le_mul (show 13≤r by omega) (show 17≤s by omega)
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_triangle_low
