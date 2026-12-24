import A211384Track22RecoverDownStrong
import A211384Track22InterpShiftSemi

/-!
# Counting the drops without two distinct prime factors and a further cofactor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

noncomputable def simpleDrops (p u v : ℕ) : Finset ℕ := by
  classical
  exact (downSet p u v).filter fun i => ¬ ShiftTriple i

theorem simpleDrops_iff : i ∈ simpleDrops p u v ↔ i ∈ downSet p u v ∧ ¬ ShiftTriple i := by
  classical
  rw [simpleDrops,mem_filter]

theorem FirstTie.simple_rate (h : FirstTie n z x y)
    (hi : 8838 ≤ i) (hn : i < n) (he : ¬ ShiftTriple i) :
    131072 * modulus i ≤ a i := by
  have hr := double_record
  have hh := h.lower (by decide : 2 ≤ 2) (by decide : 2 < 1473)
    (by omega : 3*1473 ≤ i/2) (by omega)
  have hs := mt (h.prior.shift_triple (by omega : 1 < i) hn) he
  exact (Nat.mul_le_mul_right _ (by omega : 131072 ≤ multiplier i)).trans_eq
    (multiplier_eq (by omega))

theorem FirstTie.simple_sum (h : FirstTie n z x y)
    (hp : 0 < p) (hu : 8838 ≤ u) (hv : v < n) :
    131072 * (∑ i ∈ Ioc u v ∩ simpleDrops p u v, downFee (simpleDrops p u v) p u i)
      ≤ (simpleDrops p u v).card * Q p u := by
  have hs : simpleDrops p u v ⊆ Ioc u v := by
    intro i hi
    obtain ⟨hl,ht,_⟩ := downSet_mem.mp (simpleDrops_iff.mp hi).1
    exact mem_Ioc.mpr ⟨hl,ht⟩
  rw [inter_eq_right.mpr hs, mul_sum]
  have hh (i) (hi : i ∈ simpleDrops p u v) :
      131072 * downFee (simpleDrops p u v) p u i ≤ Q p u := by
    obtain ⟨hl,ht⟩ := mem_Ioc.mp (hs hi)
    exact down_fee_cap hl (by omega) hi hp (by decide)
      (h.simple_rate (by omega) (by omega) (simpleDrops_iff.mp hi).2)
  simpa only [smul_eq_mul] using sum_le_card_nsmul (simpleDrops p u v) _ _ hh

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.simpleDrops_iff
#print axioms A211384Rounding.LastFall.FirstTie.simple_rate
#print axioms A211384Rounding.LastFall.FirstTie.simple_sum
