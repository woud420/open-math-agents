import A211384Track22FiniteGreedyOriginSevenClasses

/-!
# The seven smallest admissible prime divisors can always be packed
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem OriginSept.fit_seven (o : OriginSept z 7 r s t u v w) (he : u≤49) :
    OriginPackSeven r s t u (Min.min v 59) (Min.min w 59) := by
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have h₆ := o.hw
  have fr := (joint_orbit_factor o.fr).prime
  have fs := (joint_orbit_factor o.fs).prime
  have hr := origin_pack_primes fr (by omega)
  have hs := origin_pack_primes fs (by omega)
  have ht := origin_pack_primes (joint_orbit_factor o.ft).prime (by omega)
  have hu := origin_pack_primes (joint_orbit_factor o.fu).prime (by omega)
  have hv := origin_pack_primes (joint_orbit_factor o.fv).prime (by omega)
  have hw := origin_pack_primes (joint_orbit_factor o.fw).prime (by omega)
  have hor := odd_prime_not_even fr (by omega)
  have hos := odd_prime_not_even fs (by omega)
  obtain ⟨hi,hj,hk,hm,hp,hq,hc⟩ := origin_pack_last_case hr hs ht hu h₁ h₂ h₃ h₄ he
  have hd : u=47 → 53≤Min.min v 59 ∧ 59≤Min.min w 59 := by
    intro hh
    have := origin_pack_ge53 hv (by omega)
    have := origin_pack_ge59 hw (by omega)
    omega
  have hh {i : Nat} (hl : 11≤ i) (ho : ¬2∣i) (hl' : OriginPackLast u i) :=
    origin_pack_last hu hv hw hk he h₅ h₆ hl ho hl'
  rcases hc with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,hc,rfl,rfl⟩|hc
  · exact .inr (.inl ⟨origin_pack_first (by decide) (by decide) (by decide) (by decide) (by decide),
      ⟨11,10,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,
      hh hi hor (by unfold OriginPackLast;omega)⟩)
  · have := origin_pack_ge29 hv h₅
    have := origin_pack_ge31 hw (by omega)
    exact origin_pack_a hc (by omega) (by omega)
  by_cases hl : 7*r≤6*s
  · exact .inl ⟨origin_pack_first h₁ h₂ (by omega) hor hl,
      origin_pack_second hi (by omega) (by omega),hh (by omega) hos hc⟩
  have hd' := hh hi hor (by unfold OriginPackLast at hc ⊢;omega)
  rcases origin_pack_break hr hs h₁ h₂ hq (by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · by_cases hh' : t=43
    · obtain rfl : u=47 := by unfold originPackSevenPrimes at hu;omega
      subst t
      exact origin_pack_b (hd rfl).1 (hd rfl).2
    have hf := origin_pack_ge23 ht h₃
    have hb : t=23 ∨ t=29 ∨ t=31 ∨ t=37 ∨ t=41 := by unfold originPackSevenPrimes at ht;omega
    exact .inr (.inl ⟨origin_pack_first (by decide) h₃ (by decide) hos (by omega),
      origin_pack_special hb,hd'⟩)
  · have hf := origin_pack_ge37 ht h₃
    have hb : t=37 ∨ t=41 ∨ t=43 := by unfold originPackSevenPrimes at ht;omega
    exact .inr (.inl ⟨origin_pack_first (by decide) h₃ (by decide) hos (by omega),
      origin_pack_special_two hb,hd'⟩)
  obtain rfl : t=43 := by have := origin_pack_ge43 ht h₃;omega
  obtain rfl : u=47 := by have := origin_pack_ge47 hu h₄;omega
  exact origin_pack_c (hd rfl).1 (hd rfl).2

end A211384Rounding
#print axioms A211384Rounding.OriginSept.fit_seven
