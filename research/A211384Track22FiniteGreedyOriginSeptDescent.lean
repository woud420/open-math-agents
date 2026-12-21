import A211384Track22FiniteGreedyOriginSeptSeven

/-!
# Descent for seven prime divisors at repeated primes three and seven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_sept_repeated (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) :
    EightFactors z ∨ (SevenCluster z ∧ (p=5 ∨ 11≤p) ∧ ∃ r∈z.primeFactors,r<p) := by
  have hp := h.pair.left
  have hp' := hp.large
  have ho := h.pair.odd
  by_cases h₃ : p=3
  · subst p
    exact .inl (h.origin_sept_three hz hs hf hh)
  by_cases h₇ : p=7
  · subst p
    exact .inl (h.origin_sept_seven hz hs hf hh)
  have hu := odd_prime_not_even hp (by omega)
  have ht := joint_orbit_primes hp (by omega)
  rcases h.eight_or_cluster (by omega) hs hf hh (.inl rfl) with he|he
  · exact .inl he
  obtain ⟨p',r,s,t,u,v,w,o⟩ := he.origin_sept
  exact .inr ⟨he,by omega,h.origin_sept_away hz hs hf hh (by omega) o.card.le⟩

theorem Peak.origin_sept_repeated_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z) (hc : ¬EightFactors z)
    (hp : p=3 ∨ p=7 ∨ ∀ r∈z.primeFactors,p≤r) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨_,he,r,hr,hu⟩ := (h.origin_sept_repeated hz hs hf hh).resolve_left hc
  rcases hp with h₃|h₇|hp
  · omega
  · omega
  exact Nat.not_lt_of_ge (hp _ hr) hu

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_sept_repeated
#print axioms A211384Rounding.Peak.origin_sept_repeated_descent
