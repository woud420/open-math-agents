import Mathlib

/-!
# Degree six of the two twisting radicals

The square and cube exclusions imply that both X⁶−B/A and X⁶+B/A
are irreducible over the rationals. Use the cubic subextension first.
A putative square root inside it has norm a square root of ±B/A.
-/

namespace A211384Sixth
open Polynomial IntermediateField

private theorem irrational_pow {k n : ℕ} (hk : k≠0) (h : ∀ t : ℕ, n≠t^k)
    (q : ℚ) : q^k ≠ n := by
  intro he
  rw [← Rat.num_div_den q,div_pow] at he
  have hp : 0 < (q.den:ℚ)^k := by exact_mod_cast pow_pos q.pos k
  have he' := (div_eq_iff hp.ne').mp he
  have hz : q.num^k=(n:ℤ)*q.den^k := by exact_mod_cast he'
  have ht := congrArg Int.natAbs hz
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow,
    Int.natAbs_natCast,Int.natAbs_natCast] at ht
  have hd : q.den ∣ q.num.natAbs :=
    (Nat.pow_dvd_pow_iff hk).mp (by rw [ht];exact dvd_mul_left ..)
  obtain ⟨t,hr⟩ := hd
  apply h t
  apply Nat.eq_of_mul_eq_mul_right (pow_pos q.pos k)
  rw [←ht,hr,mul_pow,mul_comm]

private theorem extension {K : Type} [Field K] {r : K} (h₂ : ∀ t : K, t^2≠r)
    (h₃ : ∀ t : K, t^3≠r) :
    Irreducible (X^6-C r) := by
  apply X_pow_mul_sub_C_irreducible (n:=2) (m:=3)
    (X_pow_sub_C_irreducible_of_prime Nat.prime_three h₃)
  intro E _ _ x hx
  have hi : IsIntegral K x := by
    by_contra hn
    have h₀ := minpoly.eq_zero hn
    exact (X_pow_sub_C_ne_zero (by decide : 0<3) r) (hx.symm.trans h₀)
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro y hy
  apply h₂ (Algebra.norm K y)
  rw [←map_pow,hy,←adjoin.powerBasis_gen hi,Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
  simp [minpoly_gen,hx]
  ring

theorem irreducible_twists {A B : ℕ} (ha : 0<A) (hb : 0<B)
    (h₂ : ∀ t : ℕ, A*B≠t^2) (h₃ : ∀ t : ℕ, A^2*B≠t^3) :
    Irreducible (X^6-C ((B:ℚ)/A)) ∧ Irreducible (X^6+C ((B:ℚ)/A)) := by
  have h₀ : (A:ℚ) ≠ 0 := by positivity
  have hp : 0 < (B:ℚ)/A := by positivity
  have hs : ∀ t : ℚ, t^2≠(B:ℚ)/A := by
    intro t ht
    apply irrational_pow (by decide) h₂ ((A:ℚ)*t)
    rw [mul_pow,ht,Nat.cast_mul]
    field_simp
  have hc : ∀ t : ℚ, t^3≠(B:ℚ)/A := by
    intro t ht
    apply irrational_pow (by decide) h₃ ((A:ℚ)*t)
    rw [mul_pow,ht,Nat.cast_mul,Nat.cast_pow]
    field_simp
  refine ⟨extension hs hc,?_⟩
  rw [←sub_neg_eq_add,←map_neg]
  apply extension
  · intro t ht
    linarith only [sq_nonneg t,hp,ht]
  intro t ht
  exact hc (-t) (by nlinarith only [ht])

end A211384Sixth
