import A211384Track22OffsetLPoint

open Nat Finset Real
open scoped BigOperators
namespace OffsetSieve
noncomputable section

variable {M B R p : ℕ} {S P : SetP}

theorem mass_insert {p : ℕ} (hs : p∉S) :
    mass (insert p S) = ((p:ℝ)-1)⁻¹ * mass S := by
  rw [mass,prod_insert hs,mass]

def refund (R : ℕ) (S : SetP) (p : ℕ) := 999/1000 * F R S * Real.log p * mass S

theorem row_balance (hp : p∈P) (R : ℕ) :
    (∑ S ∈ P.powerset, ((if p∈S then 0 else row R S p)*mass S)) =
      main (P.erase p) (dif (F R) p)/p +
      ∑ S ∈ P.powerset, if p∈S then refund R S p else 0 := by
  have he (G : SetP → ℝ) : (∑ S ∈ P.powerset, G S) =
      ∑ S ∈ (P.erase p).powerset, (G S + G (insert p S)) := by
    rw [← split_sum (notMem_erase p P),insert_erase hp]
  rw [he,he,main,Finset.sum_div,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro S hS
  have hs : p ∉ S := fun hh => notMem_erase p P ((mem_powerset.mp hS) hh)
  rw [if_neg hs,if_pos (mem_insert_self ..),if_neg hs,if_pos (mem_insert_self ..),
    refund,mass_insert hs,row,cost]
  ring

theorem Good.sum_balance (h : Good M P) (R : ℕ) :
    (∑ S ∈ P.powerset, total P R S * mass S) =
      (∑ p ∈ P, main (P.erase p) (dif (F R) p) / p) +
      ∑ S ∈ P.powerset, 999/1000 * F R S * Real.log (number S) * mass S := by
  unfold total
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun p hp => row_balance hp R), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro S hS
  have hs := mem_powerset.mp hS
  rw [←Finset.sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs,
    (h.sub hs).log, Finset.mul_sum,Finset.sum_mul]
  rfl

theorem Good.energy_pos (h : Good M P) (hb : 1≤B) (hl : 10≤Real.log B)
    (hp : P ⊆ primesLE (B^100000)) : 1 ≤ energy P (F (B^99993)) := by
  let R := B ^ 99993
  have hu := Finset.sum_le_sum (s:=P.powerset) (fun S hS =>
    mul_le_mul_of_nonneg_right (point (h.sub (mem_powerset.mp hS)) hb hl hp)
      (h.sub (mem_powerset.mp hS)).mass_pos.le)
  simp_rw [add_mul,Finset.sum_add_distrib] at hu
  rw [h.sum_balance] at hu
  have hv := Finset.single_le_sum
    (s:=P.powerset) (f:=fun S => F R S * mass S)
    (fun S hS => mul_nonneg (le_max_left _ _) (h.sub (mem_powerset.mp hS)).mass_pos.le)
    (mem_powerset.mpr (Finset.empty_subset P))
  have he : 1 ≤ F R ∅ * mass ∅ := by
    unfold F R number mass
    rw [Nat.cast_pow,Real.log_pow]
    simp
    right
    linarith
  have ht := he.trans hv
  unfold R at ht
  unfold energy
  unfold main at hu ⊢
  linarith


end
end OffsetSieve
