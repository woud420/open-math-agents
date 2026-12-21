import A211384Track22FiniteGreedyOriginOctSwap

/-!
# All but one short-prime pattern when the least prime is thirteen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxHeartbeats 1300000 in
theorem Prior.origin_oct_thirteen (h : Prior n) (hx : 0<x) (hn : p*x≤n)
    (o : OriginOct (p*x) p r s t u v w y) (he : p=13) (hl : t≤23) (he' : 41≤w)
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


  have h₈ := origin_pack_ge29 hu (by omega)
  have h₉ := origin_pack_ge31 hv (by omega)
  have h₁₀ := origin_pack_ge43 hy (by omega)
  by_cases hl' : 37≤v
  · refine h.origin_oct_any hx hn o (by decide) (d:=w) (k:=v) (i:=u) (j:=y)
      ?_ ?_ ?_ (.inr (.inr (.inl ⟨rfl,rfl,rfl,rfl⟩))) hm ha
    · exact ⟨13,6,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
    · exact ⟨11,7,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
    exact ⟨11,7,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
  have hu' : u=29 := by unfold originPackSevenPrimes at hu hv;omega
  have hv' : v=31 := by unfold originPackSevenPrimes at hv;omega
  -- In this pattern pair 23 with y, charging it to 23, and pair 29 with 31 at 19.
  refine h.origin_oct_swap hx hn o (by decide) (d:=w) (k:=y) (i:=u) (j:=v)
    ?_ ?_ ?_ ⟨rfl,rfl,rfl,rfl⟩ hm ha
  · exact ⟨13,6,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
  · exact ⟨13,7,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
  exact ⟨9,8,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_oct_thirteen
