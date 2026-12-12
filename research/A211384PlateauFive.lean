import A211384PlateauExponent

/-!
# Coprimality in the upper square branch

The only remaining value strictly between X³/4 and 8X³ in the
short-increment branch is P = 4X³, with 5B+1 = P and 5τ+1 = 4X.
Eliminating X gives 16B+3 = τ(25τ²+15τ+3). This fixes the exact
common divisor of B, its increment and the previous term.
-/

namespace A211384PlateauFive
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Research
open A211384PlateauExponent A211384SquarePeriod
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

private theorem three {X B τ : ℕ} (hx : X%3=1)
    (hb : 5*B+1=4*X^3) (ht : 5*τ+1=4*X) :
    16*B+3=τ*(25*τ^2+15*τ+3) ∧ Nat.gcd B τ=3 ∧ Nat.gcd B (B-τ)=3 ∧ ¬ 9 ∣ B := by
  have h : 16*B+3=τ*(25*τ^2+15*τ+3) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
    calc
      _ = 16*(5*B+1)-1 := by omega
      _ = (4*X)^3-1 := by rw [hb]; congr 1; ring
      _ = _ := by rw [← ht]; ring_nf; omega
  have hτ : 3 ∣ τ := by omega
  have h₃ : 3 ∣ B := by
    have h₁ := dvd_mul_of_dvd_left hτ (25*τ^2+15*τ+3)
    omega
  have hd : 3 ∣ (25*τ^2+15*τ+3) := by
    have := dvd_pow_self τ (show 2≠0 by decide)
    have := hτ.trans this
    omega
  have hn : ¬ 9 ∣ B := by
    have h₉ : 9 ∣ τ*(25*τ^2+15*τ+3) := Nat.mul_dvd_mul hτ hd
    omega
  have ha : Nat.gcd B τ = 3 := by
    apply Nat.dvd_antisymm _ (Nat.dvd_gcd h₃ hτ)
    have h₁ := dvd_mul_of_dvd_right (Nat.gcd_dvd_left B τ) 16
    have h₂ := dvd_mul_of_dvd_left (Nat.gcd_dvd_right B τ) (25*τ^2+15*τ+3)
    rw [← h] at h₂
    exact (Nat.dvd_add_right h₁).mp h₂
  have hb' : τ ≤ B := by
    have h₁ : X ≤ X^3 := Nat.le_self_pow (by decide) _
    omega
  refine ⟨h,ha,?_,hn⟩
  apply Nat.dvd_antisymm _ (Nat.dvd_gcd h₃ (Nat.dvd_sub h₃ hτ))
  rw [← ha]
  have h₁ := Nat.gcd_dvd_left B (B-τ)
  have h₂ := Nat.gcd_dvd_right B (B-τ)
  exact Nat.dvd_gcd h₁ (by simpa [Nat.sub_sub_self hb'] using Nat.dvd_sub h₁ h₂)

private theorem subterm {B τ d : ℕ} (hg : Nat.gcd B (B-τ)=3) (hd : d ∣ B-τ)
    (h₃ : 3 ∣ d) : Nat.gcd B d = 3 := by
  apply Nat.dvd_antisymm
  · rw [← hg]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans hd)
  · exact Nat.dvd_gcd (hg ▸ Nat.gcd_dvd_left ..) h₃


/-- Every term at an even divisor of b−1 has common divisor exactly 3
with a(b), uniformly across the entire upper branch. -/
theorem common {p j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hj : a p=4^j)
    (hu : a (3*p^2)=a (3*p^2-1)+1) (hv : IsPrimePow (a (3*p^2)))
    (hsmall : a (3*p^2) < 8*(a p)^3) (hlarge : (a p)^3 < 4*a (3*p^2)) :
    let b := (3*p^2-1)/2
    let δ := a (p^2)-a (p^2-1)
    let B := a b
    let τ := B-a (b-1)
    δ^3 < 16*τ ∨
      (a (3*p^2)=4*(a p)^3 ∧ 5*τ+1=4*a p ∧ 5*B+1=4*(a p)^3 ∧
      16*B+3=τ*(25*τ^2+15*τ+3) ∧ Nat.gcd B τ=3 ∧ Nat.gcd B (a (b-1))=3 ∧
      ¬ 9 ∣ B ∧ ∀ d : ℕ, 2 ∣ d → d ∣ b-1 → Nat.gcd B (a d) = 3) := by
  let b := (3*p^2-1)/2
  let B := a b
  let τ := B-a (b-1)
  rcases dichotomy hp hp5 hj hu hv hsmall with h|⟨K,ℓ,_,_,_,_,_,hK,h⟩
  · exact Or.inl h
  right
  rcases h with ⟨hh,_⟩ | ⟨hP,h₅,ht⟩
  · exact (hlarge.not_ge hh).elim
  have hx : a p%3=1 := by
    rw [hj]
    have h : 4^j ≡ 1^j [MOD 3] := (show 4 ≡ 1 [MOD 3] by decide).pow _
    rw [one_pow] at h
    exact h
  have hb : 5*B+1=4*(a p)^3 := by
    change 5*a ((3*p^2-1)/2)+1=_
    rw [← h₅,← hK,← hu,hP]
  have ht' : 5*τ+1=4*a p := ht
  obtain ⟨hid,hg,hg',hn⟩ := three hx hb ht'
  have hm : 3 ≤ p^2 := by nlinarith
  have hτ : B-τ=a (b-1) := Nat.sub_sub_self
    (A211384Prefix.increasing (show b-1 < b by unfold b; omega)).le
  refine ⟨hP,ht,hb,hid,hg,by rwa [← hτ],hn,?_⟩
  intro d h₂ hd
  exact subterm hg' (by rw [hτ]; exact term_dvd hd)
    ((show 3 ∣ a 2 by decide).trans (term_dvd h₂))

end A211384PlateauFive
