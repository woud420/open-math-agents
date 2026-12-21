import A211384Track22FiniteGreedyOriginOctAny

/-!
# All four possible short-prime patterns when the least prime is eleven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxHeartbeats 1300000 in
theorem Prior.origin_oct_eleven (h : Prior n) (hx : 0<x) (hn : p*x≤n)
    (o : OriginOct (p*x) p r s t u v w y) (he : p=11) (hl : t≤23)
    (hm : a (p*x)=modulus (p*x)) (ha : a (3*(p*x))=modulus (3*(p*x))) :
    1296*a (3*(p*x))≤a (p*x-1)^5 := by
  have hp := (joint_orbit_factor o.fp).prime
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have h₆ := o.hw
  have h₇ := o.hy
  have hr := joint_orbit_primes (joint_orbit_factor o.fr).prime (by omega)
  have hs := joint_orbit_primes (joint_orbit_factor o.fs).prime (by omega)
  have ht := joint_orbit_primes (joint_orbit_factor o.ft).prime (by omega)
  have hu := origin_pack_primes (joint_orbit_factor o.fu).prime (by omega)
  have hv := origin_pack_primes (joint_orbit_factor o.fv).prime (by omega)
  have hw := origin_pack_primes (joint_orbit_factor o.fw).prime (by omega)
  have hy := origin_pack_primes (joint_orbit_factor o.fy).prime (by omega)
  subst p

  by_cases h : t=19
  · have h₈ := origin_pack_ge23 hu (by omega)
    have h₉ := origin_pack_ge29 hv (by omega)
    have h₁₀ := origin_pack_ge31 hw (by omega)
    have h₁₁ := origin_pack_ge37 hy (by omega)
    refine Prior.origin_oct_any ‹Prior n› hx hn o (by decide) (d:=v) (k:=y) (i:=u) (j:=w)
      ?_ ?_ ?_ (.inl ⟨rfl,rfl,rfl,rfl⟩) hm ha
    · exact ⟨9,5,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
    · exact ⟨11,6,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
    exact ⟨10,7,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
  have h₈ := origin_pack_ge29 hu (by omega)
  have h₉ := origin_pack_ge31 hv (by omega)
  have h₁₀ := origin_pack_ge37 hw (by omega)
  have h₁₁ := origin_pack_ge41 hy (by omega)
  by_cases h₁₂ : r=13
  · refine Prior.origin_oct_any ‹Prior n› hx hn o (by decide) (d:=u) (k:=v) (i:=w) (j:=y)
      ?_ ?_ ?_ (.inr (.inl ⟨rfl,rfl,rfl,rfl⟩)) hm ha
    · exact ⟨9,5,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
    · exact ⟨10,7,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
    exact ⟨7,7,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
  refine Prior.origin_oct_any ‹Prior n› hx hn o (by decide) (d:=w) (k:=v) (i:=u) (j:=y)
    ?_ ?_ ?_ (.inr (.inr (.inl ⟨rfl,rfl,rfl,rfl⟩))) hm ha
  · exact ⟨11,6,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
  · exact ⟨10,7,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
  exact ⟨9,7,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_oct_eleven
