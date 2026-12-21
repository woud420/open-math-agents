import A211384Track22FiniteGreedyOriginOctThirteen

/-!
# The only remaining odd pattern without a factor of three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginOctLast (z : Nat) := ∃ y,41≤y ∧ OriginOct z 13 17 19 23 29 31 37 y

theorem OriginOct.last (o : OriginOct z 13 r s t u v w y)
    (hl : t≤23) (he : w<41) : OriginOctLast z := by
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

  have h₈ := origin_pack_ge29 hu (by omega)
  have h₉ := origin_pack_ge31 hv (by omega)
  have h₁₀ := origin_pack_ge37 hw (by omega)
  have h₁₁ := origin_pack_ge41 hy (by omega)
  unfold originPackSevenPrimes at hu hv hw
  obtain rfl : r=17 := by omega
  obtain rfl : s=19 := by omega
  obtain rfl : t=23 := by omega
  obtain rfl : u=29 := by omega
  obtain rfl : v=31 := by omega
  obtain rfl : w=37 := by omega
  exact ⟨y,h₁₁,o⟩

theorem Peak.origin_oct_last (h : Peak 3 3 z) (hz : 27≤z)
    (hs : (test 3 3 z).oneSided (a (z-1)+2)) (hf : (test 3 3 z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 3 3 z+1)) (hc : z.primeFactors.card≤8)
    (ho : ¬2∣z) (ht : ¬3∣z) : OriginOctLast z := by
  obtain ⟨p,r,s,t,u,v,w,y,o⟩ :=
    (h.origin_sept_three hz hs hf hh).origin_oct (by omega) hc
  have hv : 5≤p := by
    have h₁ := (joint_orbit_factor o.fp).prime.large
    have h₂ : ¬2∣p := fun hd=>ho (Nat.dvd_trans hd (joint_orbit_factor o.fp).dvd)
    have h₃ : ¬3∣p := fun hd=>ht (Nat.dvd_trans hd (joint_orbit_factor o.fp).dvd)
    omega
  obtain ⟨hp,hl⟩ := h.origin_oct_limits hz hs hf hh o hv
  obtain ⟨x,hx⟩ := (joint_orbit_factor o.fp).dvd
  have hx' := Nat.pos_of_mul_pos_left (show 0<p*x by omega)
  subst z
  obtain ⟨hm,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hn := Nat.le_mul_of_pos_left (p*x) (by decide : 0<3*3)
  have hd := h.rung_fifth hz hs hf hh (by decide)
  rcases hp with hp|hp
  · exact False.elim (Nat.not_lt_of_ge
      (h.before.origin_oct_eleven hx' hn o hp hl hm ha) hd)
  by_cases he : 41≤w
  · exact False.elim (Nat.not_lt_of_ge
      (h.before.origin_oct_thirteen hx' hn o hp hl he hm ha) hd)
  subst p
  exact o.last hl (by omega)

end A211384Rounding
#print axioms A211384Rounding.OriginOct.last
#print axioms A211384Rounding.Peak.origin_oct_last
