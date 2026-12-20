import A211384Track22FiniteSpanGridPowers

/-!
# Quantitative consequences of the opposite prime interval
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem span_grid_density (hz : 0<z) (hq : 1<q)
    (he : RungPack z q u m) : q^(u*(m+1))≤z ∧ m<z.primeFactors.card := by
  obtain ⟨e,hh,h₀⟩ := he
  have h₁ := span_root_dvd (fun p hp=>(hh.1 p hp).1)
  have h₂ : (q^u)^e.card≤spanRoot e := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod' (fun p hp=>(hh.1 _ hp).2.le)
  have h₃ : e⊆z.primeFactors := by
    intro p hp
    have h := (hh.1 _ hp).1
    exact Nat.mem_primeFactors.mpr ⟨prime_iff.mp h.prime,h.dvd,by omega⟩
  exact ⟨by
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right (by positivity) h₀)
      (Nat.le_trans h₂ (Nat.le_of_dvd hz h₁)),
      Nat.lt_of_lt_of_le h₀ (Finset.card_le_card h₃)⟩

theorem Peak.span_grid_density (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 4*2^k≤q)
    (hu : 0<u) (hk : 0<k)
    (hl : (∀ r∈z.primeFactors,r=q ∨ q^u<r) ∨
      (∃ b, RungEarly q z u b ∧ 0<b ∧ q^4*b≤z)) :
    q^(2*k*u*u+u)≤z ∧ 2*k*u<z.primeFactors.card := by
  rw [show 2*k*u*u+u=u*(2*k*u+1) by ring]
  apply A211384Rounding.span_grid_density (by omega) h.pair.right.large
  rcases hl with hl|⟨b,hb,hp,hb'⟩
  · exact h.span_grid_above hz hs hf hh hd hq hu hk hl
  exact h.span_grid_power_paid hz hs hf hh hd hq hu hb hp hk hb'

end A211384Rounding
#print axioms A211384Rounding.span_grid_density
#print axioms A211384Rounding.Peak.span_grid_density
