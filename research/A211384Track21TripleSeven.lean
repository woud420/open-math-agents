import A211384Track21TripleOddList

/-!
# The remaining seventh power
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


set_option exponentiation.threshold 5000
set_option maxHeartbeats 140000000

theorem seven_low : a (2*1043000)≤2^500*a (7^7) := by
  rw [←table_eq _ (by decide) (by decide),←table_eq _ (by decide) (by decide)]
  decide +kernel

theorem seven_high : 2^500< mult 2 2086000 := by
  apply Nat.lt_of_mul_lt_mul_right (a:=a 2086000)
  rw [←mult_eq,←table_eq 2086000 (by decide) (by decide),
    ←readTerm_eq (by decide) (by decide) (by decide +kernel)]
  decide +kernel

theorem seven_impossible (h : First 7 7 (7^7)) : False := by
  have h₀ := h.dilate (by decide : 1<2*1043000) (by decide : 0<6) (by decide : 0<3)
    (.inr (by decide)) (by decide) (by decide : 7*7^7≤6*1043000) (by decide) rfl
  have h₁ := mono_product h.prior (by decide : 0<2) (by decide : 1<2086000)
    (by decide : 0<3) (.inr (by decide)) (by decide)
  rw [show 6*1043000=3*2086000 by decide] at h₀
  exact h₀.1.not_ge (seven_low.trans (Nat.mul_le_mul_right _ (seven_high.trans_le h₁).le))

theorem First.all_large_powers (h : First p q (q^i)) (hp : 7≤p) (hq : p≤q) :
    1250000<q^i := by
  by_contra! hu
  have hi : 3≤ i := by
    by_contra! hx
    have := h.hz
    have hx : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hx with rfl|rfl|rfl
    · norm_num at this
    · rw [pow_one] at h hu
      exact (h.double_all hq).not_ge hu
    exact (h.square_final hq).not_ge hu
  obtain ⟨rfl,rfl,rfl⟩ := h.power_big hp hq hi hu
  exact seven_impossible h

theorem First.small_power_residual (h : First p q (q^i)) (hq : p≤q)
    (hu : q^i≤1250000) :
    (p=3 ∨ p=5) ∧ q<87 ∧ 3≤ i ∧ powerChoices q i := by
  have hp : p≠2 := by
    intro he
    subst p
    exact h.binary_power_all.not_ge hu
  have hp' := h.hp.two_le
  have hp'' := h.hp.eq_two_or_odd
  have hh : p<7 := by
    by_contra! hs
    exact (h.all_large_powers hs hq).not_ge hu
  have hl : q<87 := by
    by_contra! hs
    exact (h.odd_power_87 (by omega) hq hs).not_ge hu
  have hi : 3≤ i := by
    by_contra! hx
    have := h.hz
    have hx : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hx with rfl|rfl|rfl
    · norm_num at this
    · rw [pow_one] at h hu
      exact (h.double_all hq).not_ge hu
    exact (h.square_final hq).not_ge hu
  have hz : 105105≤q^i := by
    by_cases he : p=3
    · subst p
      have := h.power_top.ternary_floor
      omega
    have := h.five_floor (by omega) hq
    omega
  exact ⟨by omega,hl,hi,power_choices h.hq (by omega) hi hz hu (h.far hq)⟩

end A211384Track20
#print axioms A211384Track20.seven_low
#print axioms A211384Track20.seven_high
#print axioms A211384Track20.seven_impossible
#print axioms A211384Track20.First.all_large_powers
#print axioms A211384Track20.First.small_power_residual
