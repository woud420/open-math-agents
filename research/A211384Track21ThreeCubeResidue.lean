import A211384Track21ThreeCubeChain

/-!
# A restriction modulo twelve for a narrow rise at a pure cube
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

set_option exponentiation.threshold 3000

theorem First.cube_forced_rise (h : First p p p) (hb : p≤1250001)
    (hk : 3≤k) (hk' : k≤4) :
    mult k (p-1)< mult k (p*(p-1)) := by
  have hp := h.cube_floor.1
  have hf : 5007974400≤p*(p-1) :=
    (show 5007974400≤142643*142642 by decide).trans (Nat.mul_le_mul hp (by omega))
  have hn : 3*(p*(p-1))≤p*p*p := by
    rw [←mul_assoc 3 p]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right p (by omega)) (by omega)
  have h₀ := high_three_cap hk' (by omega : 0<p-1) (by omega)
  have h₁ := high_three_far h.prior hn hf
  have h₂ := increasing.monotone (Nat.mul_le_mul_right (p*(p-1)) hk)
  rw [mult_eq 3,mult_eq k] at h₂
  have h₃ := Nat.le_of_mul_le_mul_right h₂ (pos _ (by omega))
  exact (h₀.trans (by decide +kernel : 2^2000≤2^2378)).trans_lt (h₁.trans_le h₃)

theorem First.cube_residue (h : First p p p) (hb : p≤1250001)
    (hc : mult p p- mult p (p-1)≤2^120) :
    p%12=1 := by
  have hp := h.cube_floor.1
  have h₀ := h.cube_strong.resolve_left hc.not_gt
  have h₁ : ¬3∣p+1 := fun hd => (h.cube_forced_rise hb (by decide : 3≤3)
    (by decide)).ne (h₀ _ hd).2.symm
  have h₂ : ¬4∣p+1 := fun hd => (h.cube_forced_rise hb (by decide : 3≤4)
    (by decide)).ne (h₀ _ hd).2.symm
  have h₃ : ¬3∣p := fun hd => (by omega : 3≠p)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three h.hp).mp hd)
  have := h.hp.eq_two_or_odd
  have h₄ : 3∣p-1 := by omega
  have h₅ : 4∣p-1 := by omega
  have h₆ : 12∣p-1 := (show Nat.Coprime 3 4 by decide).mul_dvd_of_dvd_of_dvd h₄ h₅
  omega

end A211384Track20
#print axioms A211384Track20.First.cube_forced_rise
#print axioms A211384Track20.First.cube_residue
