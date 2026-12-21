import A211384Track22FiniteOrbitPrefixAllows

/-!
# Descent when a deletion on each side cannot supply the required jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OrbitPrefixCap (f : Nat → Nat) (p z : Nat) :=
  ∃ i∈primeRows z, ∃ t, orbitPrefixUnique f p z i≤t ∧ ¬OrbitPrefixAllows f p z i t

theorem Peak.orbit_prefix_cap (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    {f : Nat → Nat} (hp : ∀ d,1≤d → d≤p*z/2 → f d=a d)
    (hq : ∀ d,1≤d → d≤q*z/2 → f d=a d)
    (hl : OrbitPrefixCap f p z) (hr : OrbitPrefixCap f q z) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨he,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  obtain ⟨i,hi,u,hu,hu'⟩ := hl
  obtain ⟨j,hj,v,hv,hv'⟩ := hr
  rcases h.tall_either hz hs hf hh with ht|ht
  · exact Nat.not_lt_of_ge hu (orbit_prefix_tall h.pair.left h.base hp hi he ha ht hu')
  exact Nat.not_lt_of_ge hv (orbit_prefix_tall h.pair.right h.base hq hj he hb ht hv')

theorem Peak.orbit_prefix_repeated (h : Peak p p z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    {f : Nat → Nat} (hp : ∀ d,1≤d → d≤p*z/2 → f d=a d)
    (hi : i∈primeRows z) (hl : orbitPrefixUnique f p z i≤t)
    (hr : ¬OrbitPrefixAllows f p z i t) :
    FailedComposite p p z ∧ Earlier (p*p*z) :=
  h.orbit_prefix_cap hz hc hs hh hp hp ⟨i,hi,t,hl,hr⟩ ⟨i,hi,t,hl,hr⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_prefix_cap
#print axioms A211384Rounding.Peak.orbit_prefix_repeated
