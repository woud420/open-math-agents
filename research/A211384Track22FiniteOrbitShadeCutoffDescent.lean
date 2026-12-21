import A211384Track22FiniteOrbitShadeCutoff

/-!
# Descent using only the prime factors of the base and an upper bound on its size
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitShadePrimes (z q k : Nat) :=
  z.primeFactors.filter fun r=>q<r ∧ r≤q^k

theorem Peak.orbit_shade_origin (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hc : ¬Nat.Prime z) (hk : 2≤k) (hj : 5≤ i)
    (ho : ¬OrbitPrivateShape q z z) (hv : z<(q^k+1)^k) :
    i-3≤(orbitShadePrimes z q k).card := by
  have h₀ := Nat.le_mul_of_pos_left i hi
  have h₁ := (h.step_resets (by omega) (by omega) hs hf).2.2
  have hm : multiplier (q*z)=1 := by rw [multiplier,h₁,Nat.div_self (modulus_pos _)]
  have ht := h.orbit_shade_near_count hz hs hf hh hi hp hq hw (by decide : 0<1)
    (Nat.one_mul z).symm (by omega) h.base hc hk hm ho hj (by simpa using hv)
  apply le_trans ht
  apply Finset.card_le_card
  intro r hr
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hr
  obtain ⟨hr₀,hl⟩ := Finset.mem_filter.mp ha
  have he := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr₀).2.1
  exact Finset.mem_filter.mpr ⟨hr₀,Nat.lt_of_mul_lt_mul_right (hl.trans_eq he.symm),
    Nat.le_of_mul_le_mul_right (he.trans_le hb) (tie_mass_div hr₀).1⟩

theorem Peak.orbit_shade_origin_descent (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hc : ¬Nat.Prime z) (hk : 2≤k) (hj : 5≤ i)
    (ho : ¬OrbitPrivateShape q z z) (hv : z<(q^k+1)^k)
    (hl : (orbitShadePrimes z q k).card< i-3) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>Nat.not_lt_of_ge
    (h.orbit_shade_origin hz hs hf hh hi hp hq hw hc hk hj ho hv) hl

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_shade_origin
#print axioms A211384Rounding.Peak.orbit_shade_origin_descent
