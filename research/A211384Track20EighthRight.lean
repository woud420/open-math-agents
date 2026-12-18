import A211384Track20EighthRightSize

/-!
# Bounding W whenever U divides S
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {G h W Y F A b c f U S V X : ℕ}
variable {R : ℕ} {σ : ℤ}

namespace Eighth
variable (a : Eighth A U S W G c m R σ)
include a

theorem right (hw : R≤W) (hs : S=U*V) : W^8<R^18*G^3 := by
  obtain ⟨hu,_,hg⟩ := a.size
  have hr := a.hr
  have ha : 0<A := by have := a.ha;omega
  have hw₀ : 0<W := by have := a.hw;omega
  obtain ⟨q,hq⟩ := a.ht U (by rw [hs];exact dvd_mul_right ..) dvd_rfl
  have h₀ := a.upper hw hs hq
  have h₁ : 1< m*q := by
    have h₂ := Nat.pos_of_mul_pos_left (show 0<U*q by omega)
    have := Nat.le_mul_of_pos_right m h₂
    have := a.m_large hw
    omega
  have h₂ (x : ℕ) (hx : x∣A) (hy : x∣V) (hz : x∣U) :=
    (fifth_right a.hd hq hs hx hy hz hu h₁).le
  have h₃ : A≤ m*q ∨ U≤ m*q ∨ V≤ m*q := by
    obtain ⟨i,hi⟩ := a.pa
    obtain ⟨j,hj⟩ := a.pu
    obtain ⟨s,hs'⟩ := a.ps
    obtain ⟨l,_,hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show V∣2^s by rw [←hs',hs];exact dvd_mul_left ..)
    rw [hi,hj,hl] at h₂ ⊢
    rcases le_total i j with h|h
    · rcases le_total i l with h'|h'
      · exact .inl (h₂ _ dvd_rfl (pow_dvd_pow _ h') (pow_dvd_pow _ h))
      exact .inr (.inr (h₂ _ (pow_dvd_pow _ h') dvd_rfl (pow_dvd_pow _ (h'.trans h))))
    rcases le_total j l with h'|h'
    · exact .inr (.inl (h₂ _ (pow_dvd_pow _ h) (pow_dvd_pow _ h') dvd_rfl))
    exact .inr (.inr (h₂ _ (pow_dvd_pow _ (h'.trans h)) dvd_rfl (pow_dvd_pow _ h')))
  have h₄ : m*q*W^2<R^4*G := Nat.lt_of_mul_lt_mul_left (a:=U) (by
    have h₅ := a.first.2
    rw [hq] at h₅
    have h₆ := Nat.mul_lt_mul_of_pos_left a.hu (show 0<R^3*G by positivity)
    have h₇ := Nat.mul_le_mul_right (4*m*W) h₅.le
    linarith only [h₇,h₆,Nat.zero_le (U*m*q*W^2)])
  by_cases h : A≤ m*q
  · have h₅ := Nat.mul_lt_mul_of_pos_left h₀ (pow_pos ha 2)
    have h₆ := Nat.pow_lt_pow_left ((Nat.mul_le_mul_right (W^2) h).trans_lt h₄) (by decide : 4≠0)
    have h₇ := Nat.mul_lt_mul_of_pos_left h₆ (pow_pos hr 2)
    have h₈ := Nat.mul_lt_mul_of_pos_right h₅ (pow_pos hw₀ 8)
    apply Nat.lt_of_mul_lt_mul_left (a:=G)
    have h₉ := congrArg (·*W^8) a.hg
    linarith only [h₇,h₈,h₉]
  have h₅ : W≤R^2*(m*q) := by
    rcases h₃.resolve_left h with h'|h'
    · have h₆ := Nat.le_mul_of_pos_left W (show 0<4*m by have := a.hm;positivity)
      have h₇ := Nat.mul_le_mul_left R h'
      have h₈ := Nat.le_mul_of_pos_left (R*(m*q)) hr
      linarith only [a.hu,h₆,h₇,h₈]
    apply Nat.le_of_mul_le_mul_left _ (pow_pos ha 2)
    have h₆ := Nat.mul_le_mul h₀.le h'
    linarith only [hs,a.hs,h₆]
  have h₆ := Nat.mul_le_mul_right (W^2) h₅
  have h₇ := Nat.mul_lt_mul_of_pos_left h₄ (pow_pos hr 2)
  have h₈ : W^3<R^6*G := by linarith only [h₆,h₇]
  have h₉ := Nat.pow_lt_pow_left h₈ (by decide : 3≠0)
  have h₁₀ := Nat.pow_le_pow_right hw₀ (by decide : 8≤9)
  linarith only [h₉,h₁₀]

end Eighth

end A211384Track20
#print axioms A211384Track20.Eighth.right
