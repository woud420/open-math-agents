import A211384Track22FiniteOrbitPrefixSites

/-!
# Descent from resets on two prime power chains
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_unique_reset (hp : IsPrime p) (hz : 1<z) (hi : i∈primeRows z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z))
    (hr : ∀ j k,0<j → 0<k → z=(z/i)^k*j → multiplier (p*j)=1) :
    orbitUnique p z i≤1 := by
  have hv : tieGreedy p (orbitUniqueSites p z i)=1 := by
    unfold tieGreedy
    apply List.prod_eq_one
    intro t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    obtain ⟨k,hk,hx⟩ := orbit_unique_power (Nat.zero_lt_of_lt hp.large)
      (Nat.zero_lt_of_lt hz) hj
    exact hr j k (tie_supply_iff.mp hj).1 hk hx
  have ht := orbit_unique_sites hp hz hi he ha
  rw [hv] at ht
  exact Nat.le_of_dvd (by decide) ht

def OrbitPrefixChain (f : Nat → Nat) (p z : Nat) :=
  ∃ i∈primeRows z, ¬OrbitPrefixAllows f p z i 1 ∧
    ∀ j k,0<j → 0<k → z=(z/i)^k*j → multiplier (p*j)=1

theorem Peak.orbit_prefix_chain (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    {f : Nat → Nat} (hp : ∀ d,1≤d → d≤p*z/2 → f d=a d)
    (hq : ∀ d,1≤d → d≤q*z/2 → f d=a d)
    (hl : OrbitPrefixChain f p z) (hr : OrbitPrefixChain f q z) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨he,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  obtain ⟨i,hi,hu,hu'⟩ := hl
  obtain ⟨j,hj,hv,hv'⟩ := hr
  rcases h.tall_either hz hs hf hh with ht|ht
  · have hn := orbit_prefix_tall h.pair.left h.base hp hi he ha ht hu
    rw [(orbit_prefix_cost h.pair.left h.base hp hi).2.2] at hn
    exact Nat.not_lt_of_ge (orbit_unique_reset h.pair.left h.base hi he ha hu') hn
  have hn := orbit_prefix_tall h.pair.right h.base hq hj he hb ht hv
  rw [(orbit_prefix_cost h.pair.right h.base hq hj).2.2] at hn
  exact Nat.not_lt_of_ge (orbit_unique_reset h.pair.right h.base hj he hb hv') hn

end A211384Rounding
#print axioms A211384Rounding.orbit_unique_reset
#print axioms A211384Rounding.Peak.orbit_prefix_chain
