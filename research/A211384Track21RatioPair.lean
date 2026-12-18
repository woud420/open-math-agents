import A211384Track21RatioBracket
import A211384Track21TripleCover
import A211384Track21Far

/-!
# Two distinct prime factors at a large jump before the first decrease
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


theorem reset_pair_flat (he : ¬Decrease N) (ht : p*q*z<N)
    (hp : p.Prime) (hq : q.Prime) (hz : 1<z)
    (ho : ¬2∣p ∨ ¬2∣q) (hm : a (p*q*z)=M (p*q*z))
    (hs : ∀ s∈(p*q*z).primeFactors, s=p ∨ s=q) :
    upperG p q z=1 ∧ factorG p q z=1 ∧
    mult p (q*z)=mult p z ∧ mult q (p*z)=mult q z := by
  have hz₀ : 0<z := by omega
  have hu : upperG p q z=1 := by
    rw [mul_assoc] at hm hs
    apply Nat.eq_one_of_dvd_one
    apply reset_cover hp hq hz₀ hm
    intro s hv h₁ h₂
    exact False.elim ((hs s hv).elim h₁ h₂)
  have h₁ := super he hp.pos hq.pos hz ho ht
  rw [←pairBase_product,←upperG_eq hp.pos hq.pos hz₀,hu,one_mul,
      mul_right_comm (factorG ..)] at h₁
  have h₂ := Nat.le_of_mul_le_mul_right h₁ (pos _ hz₀)
  have h₃ : factorG p q z=1 := by
    have := Nat.le_of_mul_le_mul_right (show factorG p q z*pairBase p q z≤1*pairBase p q z
      by simpa using h₂) (pairBase_pos hp.pos hq.pos hz₀)
    have := pair_gcd_pos hp.pos hq.pos hz₀
    omega
  have h₄ := upperG_eq hp.pos hq.pos hz₀
  rw [hu,one_mul] at h₄
  have h₅ := pair_budget p q z
  rw [h₃,mul_one,h₄,mul_assoc p q,mult_eq p (q*z)] at h₅
  have h₆ := pair_budget q p z
  rw [factorG,Nat.gcd_comm,←factorG,h₃,mul_one,pairBase,Nat.lcm_comm,←pairBase,h₄,
    mul_comm p q,mul_assoc q p,mult_eq q (p*z)] at h₆
  exact ⟨hu,h₃,(Nat.eq_of_mul_eq_mul_right (pos _ (Nat.mul_pos hq.pos hz₀)) h₅).symm,
    (Nat.eq_of_mul_eq_mul_right (pos _ (Nat.mul_pos hp.pos hz₀)) h₆).symm⟩

private theorem range_large_flat (hz : 1<z) (hu : p≤q) (h₇ : 7≤p)
    (hl : 5000000<p*(q*z)) (hh : q*z≤5000000) (h₀ : mult p (q*z)=mult p z) :
    False := by
  have h₁ : a (q*z)^2<a (p*(q*z)) := by
    by_cases hw : 5000000≤7*(q*z)
    · exact (range_7 hw hh).trans_le (increasing.monotone (Nat.mul_le_mul_right (q*z) h₇))
    exact far_monotone (by omega : q*z≤1165709) hl far_base
  rw [mult_eq p (q*z),h₀,sq] at h₁
  have h₄ := Nat.le_mul_of_pos_right (mult p z) (pos _ (show 0<z by omega))
  rw [←mult_eq] at h₄
  exact (Nat.lt_of_mul_lt_mul_right h₁).not_ge
    (h₄.trans (increasing.monotone (Nat.mul_le_mul_right z hu)))

theorem reset_pair_far (he : ¬Decrease N) (ht : p*q*z<N)
    (hp : p.Prime) (hq : q.Prime) (hz : 1<z)
    (ho : ¬2∣p ∨ ¬2∣q) (hm : a (p*q*z)=M (p*q*z))
    (hs : ∀ s∈(p*q*z).primeFactors, s=p ∨ s=q)
    (hu : p≤q) (hl : 5000000<p*q*z) :
    5000000<q*z := by
  have h₀ := (reset_pair_flat he ht hp hq hz ho hm hs).2.2.1
  rw [mul_assoc] at hl
  by_contra! hh
  by_cases h₂ : p=2
  · subst p
    exact (range_2 hz (Nat.mul_le_mul_right z (by omega)) hl.le hh).ne h₀.symm
  by_cases h₃ : p=3
  · subst p
    exact (range_3 hz (Nat.mul_le_mul_right z hu) hl.le hh).ne h₀.symm
  by_cases h₅ : p=5
  · subst p
    exact (range_5 hz (Nat.mul_le_mul_right z hu) hl.le hh).ne h₀.symm
  have h₇ : 7≤p := by have := hp.eq_two_or_odd; have := hp.two_le; omega
  exact range_large_flat hz hu h₇ hl hh h₀

end A211384Track20
#print axioms A211384Track20.reset_pair_flat
#print axioms A211384Track20.reset_pair_far
