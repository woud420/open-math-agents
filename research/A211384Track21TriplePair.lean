import A211384Track21TripleBand

/-!
# A lower bound on the larger prime and restrictions on all its earlier divisors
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


theorem First.triple_excluded_pair (h : First p q z) (hz : z.Prime)
    (hp : 8013≤p) (hq : p≤q) (hl : 25000≤q) :
    ∀ t : ℕ, 3*z≤t → t≤5000000 → ¬ t∣q*z-1 ∧ ¬ t∣p*z-1 := by
  have ht := h.four_threshold (by omega) hq hl
  have hf := (by decide : 5007974400≤8013*625001).trans (Nat.mul_le_mul hp ht)
  have ho := h.hp.eq_two_or_odd
  have ho' := h.hq.eq_two_or_odd
  intro t h₁ h₂
  exact ⟨h.triple_excluded hz (by omega) (by omega) (by omega) hf h₁ h₂,
    h.swap.triple_excluded hz (by omega) (by omega) (by omega)
      (hf.trans (Nat.mul_le_mul_right _ hq)) h₁ h₂⟩

theorem TopBase.triple_avoid (h : TopBase p q z) (hz : z.Prime) (hp : 8013≤p)
    (hq : p≤q) (hl : 3*z≤q) :
    5000000<q := by
  have ht := (h.odd_right (by omega) hq (by omega)).1
  have hf := (by decide : 5007974400≤8013*625001).trans (Nat.mul_le_mul hp ht)
  have ho := h.hp.eq_two_or_odd
  have hn : 3*(p*z)≤p*q*z := by
    rw [←mul_assoc,mul_comm 3 p]
    exact Nat.mul_le_mul_right z (Nat.mul_le_mul_left p (by omega))
  have h₀ := h.after (by omega : z<q) (mul_comm ..) (.inl (by omega))
  by_contra! hb
  have h₁ := triple_high_band h.prior hz.two_le hf hn hl hb
  have := h.hd
  omega

end A211384Track20
#print axioms A211384Track20.First.triple_excluded_pair
#print axioms A211384Track20.TopBase.triple_avoid
