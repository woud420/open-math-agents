import A211384Track22FiniteGreedyOriginOctCount

/-!
# Four distinct short factors above nine force the least prime to be eleven or thirteen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem OriginOct.band (o : OriginOct z p r s t u v w y)
    (hc : 4≤(originOctBand z 27).card) : t≤27 := by
  by_contra! hh
  have h₁ := o.hu
  have h₂ := o.hv
  have h₃ := o.hw
  have h₄ := o.hy
  have h₅ : originOctBand z 27⊆{p,r,s} := by
    intro i hi
    obtain ⟨hi,hl⟩ := Finset.mem_filter.mp hi
    rw [o.hset] at hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢
    omega
  have hh' := o.hr
  have hh'' := o.hs
  have he := Finset.card_le_card h₅
  rw [Finset.card_insert_of_notMem (by simp;omega),Finset.card_pair (by omega)] at he
  omega

theorem OriginOct.card (o : OriginOct z p r s t u v w y) : z.primeFactors.card=8 := by
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have h₆ := o.hw
  have h₇ := o.hy
  rw [o.hset]
  repeat rw [Finset.card_insert_of_notMem (by simp;omega)]
  rfl

theorem Peak.origin_oct_limits (h : Peak 3 3 z) (hz : 27≤z)
    (hs : (test 3 3 z).oneSided (a (z-1)+2)) (hf : (test 3 3 z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 3 3 z+1)) (o : OriginOct z p r s t u v w y)
    (hp : 5≤p) : (p=11 ∨ p=13) ∧ t≤23 := by
  have hp' := joint_orbit_primes (joint_orbit_factor o.fp).prime hp
  by_cases hl : 9<p
  · have he := h.origin_oct_count hz hs hf hh (by decide : 0<2)
      (fun i hi=>lt_of_lt_of_le hl (o.low _ hi)) o.card rfl
    have h₁ := o.hr
    have h₂ := o.hs
    have h₃ := o.ht
    have h₄ := o.band (by norm_num at he;omega)
    have hr := joint_orbit_primes (joint_orbit_factor o.fr).prime (by omega)
    have hs' := joint_orbit_primes (joint_orbit_factor o.fs).prime (by omega)
    have ht := joint_orbit_primes (joint_orbit_factor o.ft).prime (by omega)
    omega
  obtain ⟨x,hx⟩ := (joint_orbit_factor o.fp).dvd
  have hx' := Nat.pos_of_mul_pos_left (show 0<p*x by omega)
  subst z
  obtain ⟨hm,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hb := h.before.origin_oct_lift hx' (Nat.le_mul_of_pos_left _ (by decide))
    o (by omega) hm ha
  exact False.elim (Nat.not_lt_of_ge hb (h.rung_fifth hz hs hf hh (by decide)))

end A211384Rounding
#print axioms A211384Rounding.OriginOct.band
#print axioms A211384Rounding.OriginOct.card
#print axioms A211384Rounding.Peak.origin_oct_limits
