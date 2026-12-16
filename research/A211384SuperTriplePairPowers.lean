import A211384SuperTriplePairAvoid

/-!
# Removing any two prime powers from the greedy modulus
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace PairWindow

theorem modulus_rest (hb : 0<B) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, Q 2 n=2 → 2<Q 2 (n-1) → ¬Failure (2*n) B →
      ∀ x y i j b : ℕ, Nat.Prime x → Nat.Prime y → 0<b → M n∣x^i*y^j*b → C<b := by
  filter_upwards [away hb C] with n hh hv hw he x y i j b hx hy hpos hdiv
  obtain ⟨g,hg,hd,ht,hu,_⟩ := hh hv hw he x y hx hy
  have hc := ((hx.coprime_iff_not_dvd.mpr ht).pow_left i).mul_left
    ((hy.coprime_iff_not_dvd.mpr hu).pow_left j)
  exact hg.trans_le (Nat.le_of_dvd hpos (hc.symm.dvd_of_dvd_mul_left (hd.trans hdiv)))

def Shared (n L t : ℕ) := Nat.Prime t ∧ ∃ i, L<t^i ∧ t^i∣M n ∧
  ∃ p q, Nat.Prime p ∧ p∣n ∧ Nat.Prime q ∧ q∣n ∧ p≠q ∧ t^i∣(row n p).gcd (row n q)

theorem shared_away (hb : 0<B) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, Q 2 n=2 → 2<Q 2 (n-1) → ¬Failure (2*n) B →
      ∀ x y, Nat.Prime x → Nat.Prime y → ∃ t, Shared n L t ∧ t≠x ∧ t≠y := by
  filter_upwards [away hb (L+1).factorial] with n hh hv hw he x y hx hy
  obtain ⟨g,hg,hd,ht,hu,p,q,hp,h₁,hq,h₂,hne,hr⟩ := hh hv hw he x y hx hy
  obtain ⟨t,i,ht',hi,hi'⟩ := Uniform.Sampling.large_factor hg
  have h₀ : i≠0 := by rintro rfl; rw [pow_zero] at hi; omega
  have h₃ := (dvd_pow_self t h₀).trans hi'
  exact ⟨t,⟨ht',i,by omega,hi'.trans hd,p,q,hp,h₁,hq,h₂,hne,hr ▸ hi'⟩,
    fun h => ht (h ▸ h₃),fun h => hu (h ▸ h₃)⟩

theorem three_shared (hb : 0<B) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, Q 2 n=2 → 2<Q 2 (n-1) → ¬Failure (2*n) B →
      ∃ x y z, Shared n L x ∧ Shared n L y ∧ Shared n L z ∧ x≠y ∧ x≠z ∧ y≠z := by
  filter_upwards [shared_away hb L] with n hh hv hw he
  have h := hh hv hw he
  obtain ⟨x,hx,_⟩ := h 2 2 Nat.prime_two Nat.prime_two
  obtain ⟨y,hy,h₁,_⟩ := h x x hx.1 hx.1
  obtain ⟨z,hz,h₂,h₃⟩ := h x y hx.1 hy.1
  exact ⟨x,y,z,hx,hy,hz,h₁.symm,h₂.symm,h₃.symm⟩

end PairWindow

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.PairWindow.modulus_rest
#print axioms SuperGrowth.Triple.PairWindow.three_shared
