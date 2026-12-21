import A211384Track22FiniteGreedyOriginWideResidual

/-!
# Any covered family still leaves a large exact denominator
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_wide_charge (h : Peak p p z) (hz : 27≤z) (hi : 0< i)
    (j : Nat) (S : Finset Nat) (hs : S⊆z.primeFactors)
    (f : Nat → Nat) (hu : ∀ r∈S,0<f r ∧ originShortTerm p z r≤a (f r*(z-1)))
    (he : (∏ r∈S,f r)*2^j*(p+3*i)≤p*p) :
    Q 2 (i*(z-1))^j*(∏ r∈S,a (z/r))<originWideRemainder p z S*a (z-1)^S.card := by
  have hp := h.pair.left.large
  have hv : 0<∏ r∈S,a (z/r) := Finset.prod_pos fun r hr=>positive (tie_mass_div (hs hr)).1
  have h₁ := h.origin_wide_schedule hz hi j S f (fun r hr=>(hu r hr).1) he
  have h₂ := origin_wide_residual (by omega : 0<p) (by omega : 0<z) S hs
  have h₃ := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h₁ hv) h₂
  apply Nat.lt_of_mul_lt_mul_left (a:=∏ r∈S,Q (f r) (z-1))
  rw [←Nat.mul_assoc,Nat.mul_left_comm _ (originWideRemainder ..),←Finset.prod_const,
    ←Finset.prod_mul_distrib]
  refine lt_of_lt_of_le h₃ (Nat.mul_le_mul_left _ (Finset.prod_le_prod' ?_))
  intro r hr
  rw [quot]
  exact (hu r hr).2

theorem Peak.origin_wide_paid (h : Peak p p z) (hz : 27≤z) (hi : 0< i)
    (hw : 8*i≤z-1) (hp : 32*i^2≤p)
    (j : Nat) (S : Finset Nat) (hs : S⊆z.primeFactors)
    (f : Nat → Nat) (hu : ∀ r∈S,0<f r ∧ originShortTerm p z r≤a (f r*(z-1)))
    (he : (∏ r∈S,f r)*2^j*(p+3*i)≤p*p) :
    a z^(i*j)*(∏ r∈S,a (z/r))<
      originWideRemainder p z S*a (z-1)^(i*j+S.card) := by
  have h₁ : a z^i≤a (z-1)^i*Q 2 (i*(z-1)) := by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
    exact h.orbit_round_double hi hp hp hw
  have h₂ := Nat.pow_le_pow_left h₁ j
  rw [←Nat.pow_mul,Nat.mul_pow,←Nat.pow_mul] at h₂
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ h₂)
  rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm (originWideRemainder ..)]
  exact Nat.mul_lt_mul_of_pos_left (h.origin_wide_charge hz hi j S hs f hu he)
    (Nat.pow_pos (positive (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_wide_charge
#print axioms A211384Rounding.Peak.origin_wide_paid
