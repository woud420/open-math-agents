import A211384ResidueRigid

/-!
# Prime-square terms dividing the fourth power of a(p)

A unit step with a(p²) dividing a(p)⁴ forces a(p) ≡ 1 modulo 54
or a(p) ≡ 1 modulo 72. The second case alone can only arise for
a(p²)=a(p)³. Neither a(p²) nor a(p) need be a prime power.
-/

namespace A211384ResidueFourth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

private theorem residue {X k : ℕ} (hx : X % 6 = 1)
    (ha : X^k % 216 = 1) (hk : k = 2 ∨ k = 3 ∨ k = 4) :
    (k = 3 → X % 72 = 1) ∧ (k ≠ 3 → X % 54 = 1) := by
  have table : ∀ x : Fin 216, x.val % 6 = 1 →
      (x.val^2 % 216 = 1 → x.val % 54 = 1) ∧
      (x.val^3 % 216 = 1 → x.val % 72 = 1) ∧
      (x.val^4 % 216 = 1 → x.val % 54 = 1) := by decide
  rw [Nat.pow_mod] at ha
  obtain ⟨h₂,h₃,h₄⟩ := table ⟨X%216,by omega⟩ (by change (X%216)%6=1; omega)
  change (X%216)^2 % 216 = 1 → (X%216)%54 = 1 at h₂
  change (X%216)^3 % 216 = 1 → (X%216)%72 = 1 at h₃
  change (X%216)^4 % 216 = 1 → (X%216)%54 = 1 at h₄
  rcases hk with rfl|rfl|rfl
  · have := h₂ ha
    omega
  · have := h₃ ha
    omega
  · have := h₄ ha
    omega

theorem fourth {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hd : a (p^2) ∣ (a p)^4) :
    (a p % 54 = 1 ∧ (a (p^2) = (a p)^2 ∨ a (p^2) = (a p)^4)) ∨
      (a p % 72 = 1 ∧ a (p^2) = (a p)^3) := by
  have hp3 : 3 ≤ p := by omega
  obtain ⟨_,_,_,_,hb,_⟩ := A211384SquareInterval.decomposition hp hp3 hu
  obtain ⟨h6,h216,_⟩ := A211384FreeResidue.forced hp hp5 hb
  have hx := OMA.A211384.prime_increment p hp3 hp
  have hx' : a p % 6 = 1 := by omega
  have ha : a (p^2) % 216 = 1 := by omega
  rcases A211384ResidueRigid.fourth hp hp3 hu hd with h|h|h
  · rw [h] at ha
    exact Or.inl ⟨(residue hx' ha (by decide)).2 (by decide),Or.inl h⟩
  · rw [h] at ha
    exact Or.inr ⟨(residue hx' ha (by decide)).1 rfl,h⟩
  · rw [h] at ha
    exact Or.inl ⟨(residue hx' ha (by decide)).2 (by decide),Or.inr h⟩

theorem nine {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hd : a (p^2) ∣ (a p)^4) :
    9 ∣ a (p-1) := by
  have := OMA.A211384.prime_increment p (by omega) hp
  rcases fourth hp hp5 hu hd with h|h <;> omega

theorem excess {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (h9 : ¬9 ∣ a (p-1)) :
    ∃ r : ℕ, r.Prime ∧ 4*(a p).factorization r < (a (p^2)).factorization r := by
  by_contra! h
  apply h9 (nine hp hp5 hu _)
  rw [← Nat.factorization_le_iff_dvd (positive _ (pow_pos hp.pos 2)).ne'
    (pow_pos (positive _ hp.pos) 4).ne',Nat.factorization_pow]
  intro r
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases hr : r.Prime
  · exact h r hr
  · rw [Nat.factorization_eq_zero_of_not_prime _ hr]
    exact Nat.zero_le _

end A211384ResidueFourth
