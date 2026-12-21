import A211384Track22FiniteReturnSilentPrimes

/-!
# Restrictions on the silent prime at an even base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_silent_local (hr : r∈z.primeFactors) (hne : r≠2)
    (hh : JointSilent 2 (2*z) r) (ho : 2∣z) :
    (r=5 ∨ r=53 ∨ r=61 ∨ r=103 ∨ 167≤r) ∧
    (3∣z → 181≤r) ∧ (5∣z → r=5 ∨ 173≤r) ∧
    (7∣z → r=5 ∨ 103≤r) := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have hl := Nat.lt_of_le_of_ne hp.two_le (Ne.symm hne)
  have hv (x : Nat) (hx : 1<x) (ht : Nat.Prime x) (hs : x∣z) (hn : r≠x) :
      ¬2∣Q r x ∧ ¬2∣Q r (2*x) := by
    have hg := (Nat.coprime_primes hp ht).mpr hn
    have ha := hg.mul_dvd_of_dvd_of_dvd hd hs
    refine ⟨hh x hx (Nat.dvd_trans ha (Nat.dvd_mul_left ..)) (.inl hne),
      hh _ (by omega) ?_ (.inl hne)⟩
    rw [Nat.mul_left_comm r 2]
    exact Nat.mul_dvd_mul_left _ ha
  have hs := hv 2 (by decide) Nat.prime_two ho hne
  obtain ⟨ha,h₃,h₅,h₇⟩ := return_silent_primes hp hl hs.1 hs.2
  refine ⟨ha,?_,?_,?_⟩
  · intro h
    have hx := hv 3 (by decide) (by decide) h (by omega)
    by_contra! hi
    exact hx.2 ((h₃ hi).resolve_left hx.1)
  · intro h
    by_cases h₀ : r=5
    · exact .inl h₀
    have hx := hv 5 (by decide) (by decide) h h₀
    right
    have ht : r≠172 := by intro he; exact hne ((hp.eq_one_or_self_of_dvd 2 (by omega)).resolve_left (by omega)).symm
    by_contra! hi
    exact hx.2 ((h₅ (by omega)).resolve_left hx.1)
  intro h
  have hx := hv 7 (by decide) (by decide) h (by omega)
  by_contra! hi
  exact hi.1 (((h₇ (by omega)).resolve_left hx.1).resolve_left hx.2)

end A211384Rounding
#print axioms A211384Rounding.return_silent_local
