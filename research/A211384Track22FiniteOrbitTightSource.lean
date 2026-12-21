import A211384Track22FiniteOrbitTightRows

/-!
# Any one deletion leaves a large lcm after removing the part it supplies
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitTightRest (i d : Nat) : Nat :=
  (primeRows i).lcm fun e => residual (a e) (a d)

theorem orbit_tight_rest (hi : 0 < i) (hd : d ∈ primeRows i) :
    orbitTightRest i d*a d = modulus i := by
  rw [orbit_tight_modulus hi]
  have hv : a d ∣ (primeRows i).lcm a := Finset.dvd_lcm hd
  have hl : 0 < a d := positive ((prime_rows_iff hi).mp hd).1.1
  apply Nat.dvd_antisymm
  · rw [← Nat.div_mul_cancel hv]
    apply Nat.mul_dvd_mul_right
    apply Finset.lcm_dvd
    intro e he
    apply (residual_spec (positive ((prime_rows_iff hi).mp he).1.1)).mpr
    rw [Nat.div_mul_cancel hv]
    exact Finset.dvd_lcm he
  apply Finset.lcm_dvd
  intro e he
  apply (residual_spec (positive ((prime_rows_iff hi).mp he).1.1)).mp
  exact Finset.dvd_lcm (f := fun e => residual (a e) (a d)) he

theorem OrbitBand.sources (h : OrbitBand k n b)
    (hl : k ≤ t*(q-1)) (hr : t*q < n) (hb : b ≤ a (q-1))
    (hq : a q = a (q-1) + 1) (hp : 1 < q) (ht : 0 < t)
    (hbig : (b-1)*a (q-1)+b < a n) (hsmall : a n ≤ (b-1)*a (r-1)+b)
    (hd : (m+1)*(b-1) ≤ orbitStepWeight t q*a (q-1)) (hu : r-1 ≤ 2*q)
    (hm : r-1-q ≤ m) :
    ∃ i, q < i ∧ i < r ∧ (∃ d e, d ∈ primeRows i ∧ e ∈ primeRows i ∧ d ≠ e) ∧
      ∀ d ∈ primeRows i, m < (r-1-q)*orbitTightRest i d := by
  obtain ⟨i,hi,hj,he⟩ := h.spill hl hr hb hq hp ht hbig hsmall hd
  have hv := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (a q) hm) he
  have hh := Nat.lt_of_mul_lt_mul_left hv
  have hi' : 0 < i := by omega
  refine ⟨i,hi,hj,orbit_tight_many hi' (by omega) hh,?_⟩
  intro d hd'
  have := (orbit_tight_row hi' hd' (by omega : i ≤ 2*q)).2.2
  rw [← orbit_tight_rest hi' hd', ← Nat.mul_assoc] at he
  exact Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_lt_of_le he (Nat.mul_le_mul_left _ this))

end A211384Rounding
#print axioms A211384Rounding.orbit_tight_rest
#print axioms A211384Rounding.OrbitBand.sources
