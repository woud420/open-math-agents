import A211384Track22OffsetLDual

open Nat Finset Real
open scoped BigOperators
namespace OffsetSieve
noncomputable section

variable {M p : ℕ} {P S T : SetP}

theorem Good.err_prod (h : Good M P) (hS : S ⊆ P) (hT : T ⊆ P) :
    (∏ p ∈ P, costA p (fun x => J S p x * J T p x)) ≤ err S * err T := by
  have hh (Q : SetP) (hQ : Q ⊆ P) : err Q =
      ∏ p ∈ P, if p∈Q then ((p:ℝ)+1)/(p-1) else 1 := by
    rw [←Finset.prod_filter, Finset.filter_mem_eq_inter, inter_eq_right.mpr hQ]
    rfl
  rw [hh _ hS,hh _ hT,←Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun p _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    (fun p hp => err_pair (h p hp).1 _ _)

theorem Good.ap_pair (h : Good M P) (hM : 0<M) (N : ℕ) (hS : S ⊆ P) (hT : T ⊆ P)
    {d : ℕ} (hd : 0<d) (hc : M.Coprime d) (hh : ∀ p ∈ P, p.Coprime d) :
    |(∑ n ∈ range N, ap M n * bit d n * (D S n * D T n)) -
      (N : ℝ)/M/d * (if S=T then mass S else 0)| ≤ err S * err T := by
  have hi := ap_prod hM N h (fun p x => J S p x * J T p x) hd hc hh
  rw [h.avg_prod hS hT] at hi
  simp_rw [D_on hS,D_on hT,←Finset.prod_mul_distrib]
  exact hi.trans (h.err_prod hS hT)

def lin (P : SetP) (F : SetP → ℝ) (n : ℕ) :=
  ∑ S ∈ P.powerset, F S * D S n

def main (P : SetP) (F : SetP → ℝ) :=
  ∑ S ∈ P.powerset, F S ^ 2 * mass S

def norm (P : SetP) (F : SetP → ℝ) :=
  ∑ S ∈ P.powerset, |F S| * err S

theorem Good.ap_square (h : Good M P) (hM : 0<M) (N : ℕ) (F : SetP → ℝ)
    {d : ℕ} (hd : 0<d) (hc : M.Coprime d) (hh : ∀ p ∈ P, p.Coprime d) :
    |(∑ n ∈ range N, ap M n * bit d n * (lin P F n)^2) -
      (N : ℝ)/M/d * main P F| ≤ (norm P F)^2 := by
  let X := (N : ℝ)/M/d
  let E (S T : SetP) := (F S * F T) *
    ((∑ n ∈ range N, ap M n * bit d n * (D S n * D T n)) - X*(if S=T then mass S else 0))
  have h₁ : |∑ S ∈ P.powerset, ∑ T ∈ P.powerset, E S T| ≤ (norm P F)^2 := by
    rw [norm,sq,Finset.sum_mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
    intro S hS
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
    intro T hT
    unfold E
    rw [abs_mul,abs_mul,mul_mul_mul_comm (|F S|) (err S)]
    exact mul_le_mul_of_nonneg_left (h.ap_pair hM N (mem_powerset.mp hS)
      (mem_powerset.mp hT) hd hc hh) (by positivity)
  have h₂ : (∑ S ∈ P.powerset, ∑ T ∈ P.powerset,
      F S * F T * (X*(if S=T then mass S else 0))) = X * main P F := by
    rw [main,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro S hS
    rw [Finset.sum_eq_single_of_mem S hS]
    · rw [if_pos rfl];ring
    intro T _ he
    rw [if_neg (Ne.symm he),mul_zero,mul_zero]
  have h₃ : (∑ S ∈ P.powerset, ∑ T ∈ P.powerset,
      F S * F T * ∑ n ∈ range N, ap M n * bit d n * (D S n * D T n)) =
      ∑ n ∈ range N, ap M n * bit d n * (lin P F n)^2 := by
    simp_rw [Finset.mul_sum]
    rw [show (∑ S ∈ P.powerset, ∑ T ∈ P.powerset, ∑ n ∈ range N,
      F S*F T*(ap M n*bit d n*(D S n*D T n))) =
        ∑ S ∈ P.powerset, ∑ n ∈ range N, ∑ T ∈ P.powerset,
          F S*F T*(ap M n*bit d n*(D S n*D T n)) by
          exact Finset.sum_congr rfl (fun _ _ => sum_comm), sum_comm]
    refine Finset.sum_congr rfl ?_
    intro n _
    rw [lin,sq,Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by ring
  simp_rw [E,mul_sub,Finset.sum_sub_distrib] at h₁
  rw [h₂,h₃] at h₁
  exact h₁


end
end OffsetSieve
