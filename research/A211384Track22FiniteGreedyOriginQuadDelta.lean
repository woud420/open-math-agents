import A211384Track22FiniteGreedyOriginQuadChoice

/-!
# Three valuation alternatives for each private prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_quad_value (hp : 0<p) (hz : 0<z) (hl : l⊆primeRows z) (hi : i∈l) (b t : Nat) :
    (originDelta (originLeafD p b) l i).factorization t =
      originQuadHit p b i t-originQuadRest p b i t l := by
  rw [originDelta,joint_value_residual (Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hi)
    (origin_leaf_positive hp hz hl b)) (origin_leaf_positive hp hz
      (Finset.Subset.trans (Finset.erase_subset ..) hl) b)]
  rfl

theorem origin_quad_valuation (hp : 0<p) (hq : 0<q) (hz : 0<z) (hl : l⊆primeRows z)
    (hi : i∈l) (ht : IsPrime t) (hd : t∣originQuadPrivate p q b l i) :
    (max (originQuadRest p b i t l) (originQuadRest q b i t l) <
      min (originQuadHit p b i t) (originQuadHit q b i t) ∧
      originQuadHit 1 b i t<min (originQuadHit p b i t) (originQuadHit q b i t)) ∨
    (originQuadRest p b i t l<originQuadHit p b i t ∧
      originQuadRest p b i t l<originQuadRest (p*q) b i t l) ∨
    (originQuadRest q b i t l<originQuadHit q b i t ∧
      originQuadRest q b i t l<originQuadRest (p*q) b i t l) := by
  have h₀ := Nat.mul_pos hp hq
  have h₁ := origin_quad_delta hp hz hl hi b
  have h₂ := origin_quad_delta hq hz hl hi b
  have h₃ := origin_quad_delta h₀ hz hl hi b
  have h₄ := origin_quad_delta (by decide : 0<1) hz hl hi b
  rw [originQuadPrivate,(prime_iff.mp ht).dvd_iff_one_le_factorization
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.mul_pos h₁ h₂)).ne',
    joint_value_residual (Nat.mul_pos h₁ h₂) (Nat.mul_pos h₃ h₄),
    origin_value_mul h₁ h₂,origin_value_mul h₃ h₄,
    origin_quad_value hp hz hl hi,origin_quad_value hq hz hl hi,
    origin_quad_value h₀ hz hl hi,origin_quad_value (by decide : 0<1) hz hl hi] at hd
  have hx := ((prime_rows_iff hz).mp (hl hi)).1.1
  have hh := Finset.Subset.trans (Finset.erase_subset i l) hl
  have hw := Nat.dvd_mul_right p q
  have hv := Nat.dvd_mul_left q p
  apply origin_quad_choice (origin_leaf_order hw h₀ hx b t) (origin_leaf_order hv h₀ hx b t)
    (origin_leaf_mix hw h₀ hz hh b t) (origin_leaf_mix hv h₀ hz hh b t)
    (origin_leaf_mix (one_dvd _) hp hz hh b t) (origin_leaf_mix (one_dvd _) hq hz hh b t)
  change originQuadHit (p*q) b i t-originQuadRest (p*q) b i t l+
    (originQuadHit 1 b i t-originQuadRest 1 b i t l) <
    originQuadHit p b i t-originQuadRest p b i t l+(originQuadHit q b i t-originQuadRest q b i t l)
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_quad_valuation
