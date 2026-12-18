import A211384Track20FirstCrossWeight

/-!
# At a binary crossing a prime power forces another crossing near half the index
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

theorem CrossLast.binary_power (h : CrossLast 2 q z (q-2) d)
    (hq : 11≤q) (hr : r.Prime) (he : d=r^(i+1)) :
    r=2 ∨ q=11 ∧ r=3 := by
  have hodd := h.source.hq.eq_two_or_odd
  let k := 2*((q-4)/4)+1
  obtain ⟨_,h₀,_⟩ := h.power (Nat.succ_pos (2*((q-4)/4)))
    (by omega) (.inr (by omega)) hr he
  have hr₀ := hr.two_le
  change r*k<q at h₀
  by_cases hq' : q=11
  · have h₁ : k=3 := by unfold k;omega
    rw [h₁] at h₀
    omega
  left
  by_contra! h₁
  have := (Nat.mul_le_mul_right k (by omega : 3≤r)).trans_lt h₀
  unfold k at this
  omega

/-- A first binary crossing with large multiplier occurs at an index with
at least two prime factors of different values or crosses again at half scale. -/
theorem CrossLast.binary_half (h : CrossLast 2 q z (q-2) d)
    (hq : 13≤q) (hr : r.Prime) (he : d=r^(i+1)) :
    r=2 ∧ (2*((q-4)/4)+1)*z<d/2 ∧ mult 2 (d/2)< mult 2 z ∧
      ∃ y, CrossLast 2 q z (2*((q-4)/4)+1) y ∧ y≤d/2 := by
  classical
  have hr' := (h.binary_power (by omega) hr he).resolve_right (by omega)
  subst r
  let k := 2*((q-4)/4)+1
  have hk : 0<k := by unfold k;omega
  have hk₁ : 2*k≤q-2 := by unfold k;omega
  have hk₂ : ¬2∣k := by unfold k;omega
  obtain ⟨h₀,_,h₁⟩ := h.power hk hk₁ (.inr hk₂) Nat.prime_two he
  have hd : d/2=2^i := by rw [he,pow_succ];omega
  rw [←hd] at h₀ h₁
  have ht : 2*k*z<2*q*z :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by have := h.source.hz;omega)
  have hf := mono_product h.source.prior (show 0<2 by decide) h.source.hz hk (.inr hk₂) ht
  have ex : ∃ x, k*z<x ∧ mult 2 x< mult 2 z := ⟨d/2,h₀,h₁⟩
  obtain ⟨h₂,h₃⟩ := Nat.find_spec ex
  have h₄ := Nat.find_min' ex ⟨h₀,h₁⟩
  have h₅ := h.source.hz.trans_le (Nat.le_mul_of_pos_left z hk)
  have h₆ := h.right
  refine ⟨rfl,h₀,h₁,Nat.find ex,⟨h.source,h₂,by omega,by omega,h₃,?_⟩,h₄⟩
  intro x hx hy
  rcases eq_or_lt_of_le hx with he|ht
  · rwa [←he]
  exact le_of_not_gt fun h₇ => Nat.find_min ex hy ⟨ht,h₇⟩

end A211384Track20
#print axioms A211384Track20.CrossLast.binary_power
#print axioms A211384Track20.CrossLast.binary_half
