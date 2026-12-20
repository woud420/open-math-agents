import A211384Track22FiniteReturnWindow
import A211384Track22FiniteEqualNine

/-!
# Sorting only the prime deletions responsible for a given divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_fee_eq {l : List Nat} (ho : l.Pairwise (· > ·)) :
    fee p l=∏ i∈l.toFinset,Q p i := by
  induction l with
  | nil => simp [fee]
  | cons i l ih =>
    obtain ⟨h₀,h₁⟩ := List.pairwise_cons.mp ho
    have hh : i∉l.toFinset := by
      intro hi
      exact Nat.lt_irrefl _ (h₀ i (List.mem_toFinset.mp hi))
    rw [fee_cons,List.toFinset_cons,Finset.prod_insert hh,ih h₁]

theorem return_list (hp : IsPrime p) (hx : 0<x) (ha : a (p*x)=modulus (p*x))
    (hd : s∣Q p x) :
    ∃ l : List Nat, l.Pairwise (· > ·) ∧ (∀ i∈l, Removed p x i) ∧
      l.length≤s.primeFactors.card ∧ s∣fee p l := by
  obtain ⟨e,he,hl,ht⟩ := return_support hp hx ha hd
  let f := fun r=>x/r
  have hh : ∀ r∈e, Removed p x (f r) := by
    intro r hr
    obtain ⟨hi,hv⟩ := Finset.mem_erase.mp (he hr)
    obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp hv
    exact ⟨r,prime_iff.mpr hp',hi,(Nat.mul_div_cancel' hd').symm⟩
  let w := (e.image f).sort (· ≥ ·)
  have ho : w.Pairwise (· > ·) := (Finset.sortedGT_sort _).pairwise
  have hi : Set.InjOn f e := by
    intro r hr t ht heq
    have hv : r*f r=x := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp
      (Finset.mem_erase.mp (he hr)).2).2.1
    have hu : t*f t=x := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp
      (Finset.mem_erase.mp (he ht)).2).2.1
    apply Nat.mul_right_cancel (Nat.pos_of_mul_pos_left (by rw [hu];exact hx : 0<t*f t))
    rw [hu,←heq,hv]
  refine ⟨w,ho,?_,by simp [w,Finset.card_image_of_injOn hi,hl],?_⟩
  · intro i hw
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (Finset.mem_sort (α:=Nat) (r:=(· ≥ ·)) |>.mp hw)
    exact hh r hr
  rw [return_fee_eq ho,show w.toFinset=e.image f by simp [w],Finset.prod_image hi]
  apply Nat.dvd_trans ht
  apply Finset.prod_dvd_prod_of_dvd
  intro r hr
  have hm := (Finset.mem_erase.mp (he hr)).2
  have hv := (tie_mass_div hm).1
  apply (residual_spec (positive (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hv))).mpr
  rw [←quot p (x/r)]
  exact Nat.mul_dvd_mul_left _ (divides (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hm).2.1))

end A211384Rounding
#print axioms A211384Rounding.return_fee_eq
#print axioms A211384Rounding.return_list
