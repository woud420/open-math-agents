import A211384Track22FiniteOrbitSevenCut

/-!
# Counting primes above a divisor threshold instead of using the size of the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def orbitAbove (z t : Nat) := z.primeFactors.filter (t≤·)

theorem orbit_above_count (hz : 0<z) (hh : l.Pairwise (· < ·))
    (hf : ∀ p∈l, Factor z p ∧ t≤p) :
    l.length≤(orbitAbove z t).card := by
  have h₀ : l.toFinset⊆orbitAbove z t := by
    intro p hp
    obtain ⟨fp,hp⟩ := hf p (List.mem_toFinset.mp hp)
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨prime_iff.mp fp.prime,fp.dvd,hz.ne'⟩,hp⟩
  rw [←List.toFinset_card_of_nodup (hh.imp (fun h=>ne_of_lt h))]
  exact Finset.card_le_card h₀

theorem orbit_above_vacant (hz : 0<z) (ht : 1<t) (ha : 1<b)
    (hl : (orbitAbove z t).card≤k) :
    ∃ u, t≤u ∧ u≤b^k*t ∧ SpanVacant z b u := by
  by_contra! hh
  obtain ⟨l,ho,h₁,hf⟩ := span_grid_filled ht ha hh
  have h₂ := orbit_above_count hz ho hf
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_above_count
#print axioms A211384Rounding.orbit_above_vacant
