import A211384Track22FiniteOrbitTrimCover

/-!
# Uniform growth outside a set of exceptional factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_trim_high (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (S : Finset Nat) (ht : S⊆z.primeFactors)
    (hi : S.card-1+2≤ i)
    (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (f : Nat → Nat) (hu : ∀ r∈S,0<f r ∧ ¬2∣f r)
    (h₀ : ∀ r∈S,a (q*(z/r))≤a (f r*(z-1)))
    (he : 3*(∏ r∈S,f r)≤q)
    (hd : Q q z∣t*(∏ r∈S,cofaceFree q z (z/r))) (hb : 0<t) :
    a (z-1)^(i-(S.card-1+2))*orbitTrimGcd q z S≤t := by
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have ha := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at ha
  exact orbit_trim_family (positive (by omega)) (positive (Nat.mul_pos hq' (by omega)))
    hi ha.le (h.orbit_trim_run (by omega) hp hq hw S f hu h₀ he)
    (orbit_trim_cover hq' (by omega) ht hd hb)

theorem Peak.orbit_trim_fuel (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (S : Finset Nat) (ht : S⊆z.primeFactors)
    (hi : S.card-1+2≤ i)
    (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (f : Nat → Nat) (hu : ∀ r∈S,0<f r ∧ ¬2∣f r)
    (h₀ : ∀ r∈S,a (q*(z/r))≤a (f r*(z-1)))
    (he : 3*(∏ r∈S,f r)≤q) :
    a (z-1)^(i-(S.card-1+2))*orbitTrimGcd q z S≤orbitTrimFuel q z S := by
  have hb := (h.step_resets (by omega) (by omega) hs hf).2.2
  exact h.orbit_trim_high hz hs hf hh S ht hi hp hq hw f hu h₀ he
    (orbit_trim_supply h.pair.right (by omega) hb)
    (orbit_trim_pos (Nat.zero_lt_of_lt h.pair.right.large))

theorem Peak.orbit_trim_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (S : Finset Nat) (ht : S⊆z.primeFactors)
    (hi : S.card-1+2≤ i)
    (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (f : Nat → Nat) (hu : ∀ r∈S,0<f r ∧ ¬2∣f r)
    (h₀ : ∀ r∈S,a (q*(z/r))≤a (f r*(z-1)))
    (he : 3*(∏ r∈S,f r)≤q)
    (hl : orbitTrimFuel q z S<a (z-1)^(i-(S.card-1+2))*orbitTrimGcd q z S) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>not_lt_of_ge
    (h.orbit_trim_fuel hz hs hf hh S ht hi hp hq hw f hu h₀ he) hl

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_trim_high
#print axioms A211384Rounding.Peak.orbit_trim_fuel
#print axioms A211384Rounding.Peak.orbit_trim_descent
