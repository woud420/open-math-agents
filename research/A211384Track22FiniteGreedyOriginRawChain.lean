import A211384Track22FiniteGreedyOriginRawUpper

/-!
# Paying for common factors makes every surviving prime follow a chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originTrimClean (x b i : Nat) := ∏ j∈i.divisors,originTrim x b j
def originTrimTrunk (x b i : Nat) := ∏ j∈i.properDivisors,originTrim x b j

theorem origin_trim_chain (hx : 0<x) (h₁ : i∣x) (h₂ : j∣x)
    (hv : 0<(originTrim x b i).factorization t)
    (hu : 0<(originTrim x b j).factorization t) : i∣j ∨ j∣i := by
  by_contra! h
  have h₃ : i<x := by
    apply Nat.lt_of_not_ge
    intro he
    have := Nat.le_of_dvd hx h₁
    exact h.2 (by rwa [show i=x by omega])
  have h₄ : j<x := by
    apply Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) h₂)
    exact fun he=>h.1 (by rwa [he])
  have hh := (origin_trim_coprime (Nat.mem_properDivisors.mpr ⟨h₁,h₃⟩)
    (Nat.mem_properDivisors.mpr ⟨h₂,h₄⟩) h.1 h.2 b).gcd_eq_one
  have he := congrArg (fun n:Nat=>n.factorization t) hh
  rw [Nat.factorization_gcd (origin_trim_pos ..).ne' (origin_trim_pos ..).ne',Finsupp.inf_apply,
    Nat.factorization_one,Finsupp.zero_apply] at he
  omega

theorem origin_trim_select (hz : 0<z)
    (hi : 0< i) (hd : i∣z) (t : Nat) :
    (originTrimTrunk z b i).factorization t=0 ∨
    ∃ u,CornerIndex i u ∧ (originTrimTrunk z b i).factorization t=(originTrimClean z b u).factorization t := by
  let l := i.properDivisors.filter (fun u=>0<(originTrim z b u).factorization t)
  have h₀ : ∀ u∈i.properDivisors,originTrim z b u≠0 :=
    fun _ _=>(origin_trim_pos ..).ne'
  rw [originTrimTrunk,Nat.factorization_prod h₀,Finsupp.finsetSum_apply]
  rcases l.eq_empty_or_nonempty with h|h
  · left
    apply Finset.sum_eq_zero
    intro u hu
    exact Nat.eq_zero_of_not_pos (fun hv=>by
      have hx : u∈l := Finset.mem_filter.mpr ⟨hu,hv⟩
      rw [h] at hx
      exact Finset.notMem_empty u hx)
  right
  obtain ⟨u,hu,hm'⟩ := Finset.exists_max_image _ id h
  obtain ⟨hu',hv⟩ := Finset.mem_filter.mp hu
  have hx := (corner_row_iff hi).mp hu'
  refine ⟨u,hx,?_⟩
  have sub : u.divisors⊆i.properDivisors := by
    intro j hj
    have hj' := (Nat.mem_divisors.mp hj).1
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_trans hj' hx.2.2,
      lt_of_le_of_lt (Nat.le_of_dvd hx.1 hj') hx.2.1⟩
  rw [originTrimClean,Nat.factorization_prod (fun j hj=>h₀ j (sub hj)),Finsupp.finsetSum_apply]
  symm
  apply Finset.sum_subset sub
  intro j hj hn
  apply Nat.eq_zero_of_not_pos
  intro hv'
  have hj' := (corner_row_iff hi).mp hj
  apply hn
  refine Nat.mem_divisors.mpr ⟨?_,hx.1.ne'⟩
  rcases origin_trim_chain hz (Nat.dvd_trans hj'.2.2 hd) (Nat.dvd_trans hx.2.2 hd) hv' hv with h|h
  · exact h
  exact dvd_of_eq (Nat.le_antisymm (hm' _ (Finset.mem_filter.mpr ⟨hj,hv'⟩)) (Nat.le_of_dvd hj'.1 h))

end A211384Rounding
#print axioms A211384Rounding.origin_trim_select
