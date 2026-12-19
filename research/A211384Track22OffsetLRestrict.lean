import A211384Track22OffsetLOrth

open Nat Finset Real
open scoped BigOperators
namespace OffsetSieve
noncomputable section

variable {M p : ℕ} {P S : SetP}

theorem split_sum (hp : p∉P) (F : SetP → ℝ) :
    (∑ S ∈ (insert p P).powerset, F S) =
      ∑ S ∈ P.powerset, (F S + F (insert p S)) := by
  rw [powerset_insert, Finset.sum_union, Finset.sum_image, Finset.sum_add_distrib]
  · intro S hS T hT he
    have hs : p∉S := fun h => hp ((mem_powerset.mp hS) h)
    have ht : p∉T := fun h => hp ((mem_powerset.mp hT) h)
    simpa [hs, ht] using congrArg (fun V : SetP => V.erase p) he
  rw [Finset.disjoint_left]
  intro S hS hT
  obtain ⟨U,_,rfl⟩ := mem_image.mp hT
  exact hp ((mem_powerset.mp hS) (mem_insert_self ..))

def dif (F : SetP → ℝ) (p : ℕ) (S : SetP) := F S - F (insert p S)

theorem at_prime (hp : p∉P) (hpr : p.Prime) (F : SetP → ℝ) {n : ℕ} (hd : p∣n) :
    lin (insert p P) F n = lin P (dif F p) n := by
  rw [lin,split_sum hp,lin]
  refine Finset.sum_congr rfl ?_
  intro S hS
  have hs : p∉S := fun h => hp ((mem_powerset.mp hS) h)
  have he : D (insert p S) n = - D S n := by
    rw [D,prod_insert hs,D]
    have ha : J (insert p S) p (bit p n) = -1 := by
      have hh : 0<(p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hpr.one_lt)
      simp only [J,mem_insert_self,bit,hd,↓reduceIte,mul_one]
      field_simp
      ring
    rw [ha, neg_one_mul]
    congr 1
    exact Finset.prod_congr rfl (fun q hq => by simp [J,hq])
  rw [he,dif]
  ring

theorem Good.ap_prime (h : Good M P) (hM : 0<M) (N : ℕ) (F : SetP → ℝ) (hp : p∈P) :
    |(∑ n ∈ range N, ap M n * bit p n * (lin P F n)^2) -
      (N : ℝ)/M/p * main (P.erase p) (dif F p)| ≤ (norm (P.erase p) (dif F p))^2 := by
  have ⟨h₁,h₂⟩ := h p hp
  have hh : ∀ q ∈ P.erase p, q.Coprime p := fun q hq =>
    (Nat.coprime_primes (h q (mem_of_mem_erase hq)).1 h₁).mpr (mem_erase.mp hq).1
  have he (n : ℕ) : ap M n * bit p n * (lin P F n)^2 =
      ap M n * bit p n * (lin (P.erase p) (dif F p) n)^2 := by
    by_cases hd : p∣n
    · have := at_prime (notMem_erase p P) h₁ F hd
      rw [insert_erase hp] at this; simp [this]
    simp [bit,hd]
  simp_rw [he]
  exact (h.sub (erase_subset p P)).ap_square hM N _ h₁.pos h₂ hh

theorem Good.ap_all (h : Good M P) (hM : 0<M) (N : ℕ) (F : SetP → ℝ) :
    |(∑ n ∈ range N, ap M n * (lin P F n)^2) -
      (N : ℝ)/M * main P F| ≤ (norm P F)^2 := by
  simpa [bit] using h.ap_square hM N F (Nat.one_pos) (Nat.coprime_one_right M)
    (fun p _ => Nat.coprime_one_right p)


end
end OffsetSieve
