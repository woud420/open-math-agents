import A211384Track20LargerAll
import A211384Aligned20Cap
import A211384Aligned24Force

/-!
# Earlier quotient losses or a long interval at an aligned pair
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
open A211384Reflect19
variable {l V : ℕ}

theorem long_gap (h : Aligned n p q l V) (he : ¬Decrease n) :
    105105≤q-p ∧ 2^122≤ mult 2 (q-p) ∧ 2^122≤V ∧
    a (p-1)+a (q-p)=a (q-1) := by
  obtain ⟨hp,hl,hn⟩ := h.limits
  have h₀ := (h.strong_gap he).1
  have h₁ := h.order
  have h₂ : 120000≤p-1 := by
    by_contra! hh
    have h₃ := Nat.mul_le_mul_left l h₀
    rw [←h.cofactor.1] at h₃
    have h₄ := Nat.mul_le_mul (show l+1≤20 by omega) (show p≤120000 by omega)
    exact bounded _ (by rw [h.first];omega) h.bad
  have h₃ := (high_binary he h₂ (by omega)).trans (h.doubling he).1
  have h₄ : 105105≤q-p := by
    by_contra! hh
    have h₅ : a (2*(q-p))≤(2^122-1)*a (q-p) := upperRows_sound
      (xs:=[7559,26162,44369,56489,71609,89099,105104]) (by decide +kernel)
      (by omega : 2≤q-p) (by omega : q-p≤105104)
    rw [mult_eq] at h₅
    have := Nat.le_of_mul_le_mul_right h₅ (pos _ (by omega))
    omega
  obtain ⟨hg,hv,_⟩ := h.grid_split he
  have h₅ := increasing.monotone (Nat.mul_le_mul_right (q-p) hl)
  rw [mult_eq,mult_eq l,hv] at h₅
  have h₆ := Nat.le_of_mul_le_mul_right h₅ (pos _ (by omega))
  have h₇ := OMA.A211384.prime_increment _ h.odd h.left
  have h₈ := OMA.A211384.prime_increment _ (by omega : 3≤q) h.right
  have h₉ := increasing h.order
  exact ⟨h₄,h₃,h₃.trans h₆,by omega⟩

end A211384Track20
#print axioms A211384Track20.long_gap
