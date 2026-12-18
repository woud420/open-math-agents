import A211384Track20WidthSide

/-!
# A decrease supported on the two cofactors for short prime gaps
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
variable {l V s : ℕ}

theorem local_obstruction (h : Aligned n p q l V) (hq : q≤2500001)
    (ht : q-p≤105104) : Aligned.Cross l (l+1) (q-p) := by
  by_contra he
  obtain ⟨y,hp,hy,_,heq⟩ := aligned_even_side h he
  have h₀ := aligned_local_gap h he hq
  have h₁ := Nat.mul_le_mul_left l h₀
  rw [←h.cofactor.1] at h₁
  by_cases hv : 120000≤y
  · have h₂ := high_seed_two hv (by omega)
    rw [heq] at h₂
    exact h₂.not_gt (binary_strict_cap h.grid_gap.1 ht)
  have h₂ := Nat.mul_le_mul (show l+1≤14 by omega) (show p≤120000 by omega)
  exact bounded _ (by rw [h.first];omega) h.bad

theorem reduced_record (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=u*d) (ho : ¬2∣u) (hf : ∀ r, r.Prime → r∣u → r∣l+1)
    (hs : (2∣l ∧ s∣l+1) ∨ (2∣l+1 ∧ s∣l)) :
    mult 2 (s*d)=mult 2 (q-p) ∧ 2^122≤ mult 2 (s*d) := by
  obtain ⟨_,hb,f,hh,_⟩ := reduced_width h he ht ho hf
  have hv := f.binary he hs
  exact ⟨hv.trans (hh 2 (by omega)),hb.trans_eq hv.symm⟩

end A211384Track20
#print axioms A211384Track20.local_obstruction
#print axioms A211384Track20.reduced_record
