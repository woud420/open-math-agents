import A211384Track21Strict
import A211384Track20WidthSide

/-!
# Local decreases for aligned prime pairs without a gap bound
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

theorem width_cross (h : Aligned n p q l V) (hq : q≤2500001) :
    Aligned.Cross l (l+1) (q-p) := by
  by_contra he
  obtain ⟨y,_,hy,hl,heq⟩ := aligned_even_side h he
  have hs := strict_row_2 (aligned_local_gap h he hq) hl (by omega)
  exact hs.ne heq.symm

theorem width_scale (h : Aligned n p q l V) (he : ¬Decrease n)
    (hs : 3≤ s) (hf : (2∣l ∧ s∣l+1) ∨ (2∣l+1 ∧ s∣l)) :
    mult 2 (s*(q-p))=mult 2 (q-p) ∧ 2500000< s*(q-p) := by
  have ht := (long_gap h he).1
  have h₁ := aligned_end h (mt h.cross_decrease he) hf
  refine ⟨h₁,?_⟩
  by_contra! hh
  exact (strict_row_2 (by omega : 8645≤q-p) (Nat.mul_le_mul_right _ hs) hh).ne h₁.symm

theorem width_final (h : Aligned n p q l V) (he : ¬Decrease n) :
    2500001<q ∧ 5000000<n-1 ∧
      ∀ s : ℕ, s.Prime → ((2∣l ∧ s∣l+1) ∨ (2∣l+1 ∧ s∣l)) →
        2500000< s*(q-p) := by
  have hg : ∀ s : ℕ, s.Prime → ((2∣l ∧ s∣l+1) ∨ (2∣l+1 ∧ s∣l)) →
      2500000< s*(q-p) := by
    intro s hs hf
    have hs' := hs.two_le
    have hs'' : 3≤ s := by
      by_contra! hh
      rw [show s=2 by omega] at hf
      omega
    exact (width_scale h he hs'' hf).2
  obtain ⟨_,hl,hn⟩ := h.limits
  have h₀ : 2500000<q-1 := by
    rw [h.cofactor.2.1]
    by_cases hd : 2∣l
    · exact (width_scale h he (by omega : 3≤l+1) (.inl ⟨hd,dvd_refl _⟩)).2
    exact (width_scale h he (by omega : 3≤l) (.inr ⟨by omega,dvd_refl _⟩)).2.trans_le
      (Nat.mul_le_mul_right _ (Nat.le_succ l))
  exact ⟨by omega,by omega,hg⟩

theorem reduced_scale {u : ℕ} (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=u*d) (ho : ¬2∣u) (hf : ∀ r, r.Prime → r∣u → r∣l+1)
    (hs : 3≤ s) (hm : (2∣l ∧ s∣l+1) ∨ (2∣l+1 ∧ s∣l)) :
    2500000< s*d ∧ mult 2 (s*d)=mult 2 (q-p) := by
  obtain ⟨hd,_,f,hh,_⟩ := reduced_width h he ht ho hf
  have hv := f.binary he hm
  refine ⟨?_,hv.trans (hh 2 (by omega))⟩
  by_contra! hl
  exact (strict_row_2 (by omega : 8645≤d) (Nat.mul_le_mul_right d hs) hl).ne hv.symm

end A211384Track20
#print axioms A211384Track20.width_cross
#print axioms A211384Track20.width_scale
#print axioms A211384Track20.width_final
#print axioms A211384Track20.reduced_scale
