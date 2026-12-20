import A211384Track22FiniteGreedyOriginClean

/-!
# A chain of large valuations captures the product of all surviving factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginLaminar (z b : Nat) := ∀ i,0< i → i∣z → OriginMinor z i b

theorem origin_laminar (hp : 0<p) (hz : 0<z) (hm : ¬OriginAnyCollision p z b) :
    OriginLaminar (p*p*z) (Nat.lcmUpto b) := by
  intro i hi hd
  by_contra ht
  have hu := origin_minor_shared hi ht
  have hl : i < p*p*z := by
    apply Nat.lt_of_le_of_ne (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hp hp) hz) hd)
    rintro rfl
    obtain ⟨_,_,_,⟨_,h₀,h₁,_⟩,_⟩ := hu
    exact h₁ h₀
  exact hm ⟨i,hd,hl,hu⟩

theorem OriginLaminar.chain (hm : OriginLaminar z b) (hb : 0<b)
    (hi : 0< i) (hj : 0<j) (h₁ : i∣z) (h₂ : j∣z)
    (hv : 0<(originPure b i).factorization t)
    (hu : 0<(originPure b j).factorization t) : i∣j ∨ j∣i := by
  by_contra! h
  have hd := hm i hi h₁ j ⟨hj,h₂,h.2,h.1⟩
  have h₃ := mul_pos_of_step hi
  have h₄ := mul_pos_of_step hj
  have h₅ := joint_value_dvd (Nat.gcd_pos_of_pos_left _ h₃) hb hd t
  rw [Nat.factorization_gcd h₃.ne' h₄.ne',Finsupp.inf_apply] at h₅
  rw [originPure,joint_value_residual h₃ hb] at hv
  rw [originPure,joint_value_residual h₄ hb] at hu
  rcases min_le_iff.mp h₅ with h|h <;> omega

theorem OriginLaminar.select (hm : OriginLaminar z b) (hb : 0<b)
    (hi : 0< i) (hd : i∣z) (t : Nat) :
    (originTrunk b i).factorization t=0 ∨
    ∃ u,CornerIndex i u ∧ (originTrunk b i).factorization t=(originClean b u).factorization t := by
  let l := i.properDivisors.filter (fun u=>0<(originPure b u).factorization t)
  have h₀ : ∀ u∈i.properDivisors,originPure b u≠0 :=
    fun u h=>(origin_pure_pos ((corner_row_iff hi).mp h).1 _).ne'
  rw [originTrunk,Nat.factorization_prod h₀,Finsupp.finsetSum_apply]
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
  rw [originClean,Nat.factorization_prod (fun j hj=>h₀ j (sub hj)),Finsupp.finsetSum_apply]
  symm
  apply Finset.sum_subset sub
  intro j hj hn
  apply Nat.eq_zero_of_not_pos
  intro hv'
  have hj' := (corner_row_iff hi).mp hj
  apply hn
  refine Nat.mem_divisors.mpr ⟨?_,hx.1.ne'⟩
  rcases hm.chain hb hj'.1 hx.1 (Nat.dvd_trans hj'.2.2 hd) (Nat.dvd_trans hx.2.2 hd) hv' hv with h|h
  · exact h
  exact dvd_of_eq (Nat.le_antisymm (hm' _ (Finset.mem_filter.mpr ⟨hj,hv'⟩)) (Nat.le_of_dvd hj'.1 h))

end A211384Rounding
#print axioms A211384Rounding.OriginLaminar.select
