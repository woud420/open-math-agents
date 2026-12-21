import A211384Track22FiniteOrbitPrivateTriple

/-!
# An index bound for all products of powers of two different primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_private_front (hy : 1<y) (hm : multiplier (q*y)≤b)
    (hv : v∈orbitPrivate q z t b y) :
    ∃ r∈y.primeFactors, v∣y/r := by
  have h₀ := orbit_private_dvd hv
  have h₁ : v<y := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) h₀) ?_
    rintro rfl
    exact Nat.not_lt_of_ge hm (Finset.mem_filter.mp hv).2.1
  obtain ⟨r,x,hr,he,hx⟩ := prime_deletion h₁ h₀
  refine ⟨r,Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,⟨x,he⟩,by omega⟩,?_⟩
  rwa [he,Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt hr.large)]

theorem Peak.orbit_private_two_primes (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y) (hn : y<2^n)
    (ht : 0<t) (hl : t*Nat.lcmUpto b^n*a (z-1)<a (z-1)^(i-2))
    (hm : multiplier (q*y)≤b)
    (hr : r∈y.primeFactors) (hs' : s∈y.primeFactors) (ho : r<s)
    (hk : ∀ u∈y.primeFactors,u=r ∨ u=s) :
    s≤q*y/(z-1) ∧ r*s≤2*(q*y/(z-1)) := by
  have hy' := Nat.zero_lt_of_lt hy
  have hr' := (Nat.mem_primeFactors.mp hr).2.1
  have hs₀ := (Nat.mem_primeFactors.mp hs').2.1
  have h₁ : CornerIndex y (y/r) := ⟨(tie_mass_div hr).1,(tie_mass_div hr).2,Nat.div_dvd_of_dvd hr'⟩
  have h₂ : CornerIndex y (y/s) := ⟨(tie_mass_div hs').1,(tie_mass_div hs').2,Nat.div_dvd_of_dvd hs₀⟩
  have h₃ : ∀ v∈orbitPrivate q z t b y,v∣y/r ∨ v∣y/s := by
    intro v hv
    obtain ⟨u,hu,hu'⟩ := orbit_private_front hy hm hv
    rcases hk u hu with rfl|rfl
    · exact .inl hu'
    exact .inr hu'
  have h₄ := orbit_private_pay h.pair.right h₁.1 h₂.1 hy'
    (show y∣z from ⟨d,he.trans (Nat.mul_comm ..)⟩) hn h₃
  have h₅ : y/(y/r)≤y/(y/s) := by
    rw [Nat.div_div_self hr' hy'.ne',Nat.div_div_self hs₀ hy'.ne']
    exact ho.le
  have h₆ := h.orbit_fork_order hz hs hf hh hi hp hq hw hd he hg
    (Nat.mul_pos ht (Nat.pow_pos (Nat.lcmUpto_pos b))) hl h₁ h₂ h₄ h₅
  rw [Nat.div_div_self hr' hy'.ne',Nat.div_div_self hs₀ hy'.ne'] at h₆
  exact ⟨h₆.2.2.1,h₆.2.2.2.1⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_private_front
#print axioms A211384Rounding.Peak.orbit_private_two_primes
