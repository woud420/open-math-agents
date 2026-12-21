import A211384Track22FiniteOrbitFinalRound

/-!
# A bound for all pairs above the two-prime threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_final_index (hz : q<z) (hr : r∈z.primeFactors)
    (hm : q<u*r) : q*(z/r)≤u*(z-1) := by
  have h₁ := (Nat.div_lt_iff_lt_mul (Nat.mem_primeFactors.mp hr).1.pos).mpr hm
  exact le_trans (origin_wide_ceiling hz hr) (Nat.mul_le_mul_right _ h₁)

theorem Peak.orbit_final_cover (h : Peak p q z)
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
    (hl : r<s) (hm : s<q) (he : 2*q≤r*s) :
    a z^i*(a (q*(z/r))*a (q*(z/s)))≤a (z-1)^(i+1)*a (q*z) := by
  have hz := h.base
  obtain ⟨hr',hr₀,_⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨hs',hs₀,_⟩ := Nat.mem_primeFactors.mp hs
  have hc := ((Nat.coprime_primes hr' hs').mpr hl.ne).mul_dvd_of_dvd_of_dvd hr₀ hs₀
  have h₀ := Nat.le_of_dvd (by omega : 0<z) hc
  have hq' := h.pair.right.large
  have hp' := h.pair.left.large
  have h₁ := Nat.le_mul_of_pos_left i hi
  obtain ⟨u,v,hu,hv,ho,ha,hb,hc⟩ := orbit_final_round (by omega : 300≤q) hr'.one_lt hl hm he
  have h₂ : 5*(u*(v*(z-1)))≤4*(q*z) := by
    rw [←Nat.mul_assoc u v,←Nat.mul_assoc,←Nat.mul_assoc 4]
    exact Nat.mul_le_mul hc (Nat.sub_le _ _)
  have h₃ : u*(v*(z-1))<p*q*z := by
    rw [Nat.mul_assoc]
    exact lt_of_le_of_lt (by omega : u*(v*(z-1))≤q*z) (lt_index hp' (by positivity))
  have h₄ := h.before.origin_short_product hu hv (by omega : 1<z-1) (.inl ho) h₃
    (orbit_final_index (by omega) hr ha) (orbit_final_index (by omega) hs hb) le_rfl le_rfl
  apply le_trans (Nat.mul_le_mul_left _ h₄)
  rw [←Nat.mul_assoc,Nat.pow_succ,Nat.mul_right_comm (a (z-1)^i)]
  exact Nat.mul_le_mul_right _ (h.orbit_final_run hi hp hq hw h₂)

end A211384Rounding
#print axioms A211384Rounding.orbit_final_index
#print axioms A211384Rounding.Peak.orbit_final_cover
