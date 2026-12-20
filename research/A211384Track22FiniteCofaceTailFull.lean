import A211384Track22FiniteCofaceTailCut

/-!
# Each selected deletion loses a product of entire primary components
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e L E : Finset Nat} {D C W V : Nat → Nat}

theorem fullPart_prod_dvd (hl : l⊆x.primeFactors) (hd : ∀ t∈l,fullPart x t∣d) :
    (∏ t∈l,fullPart x t)∣d := by
  induction l using Finset.induction_on with
  | empty => simp
  | @insert t l hn ih =>
    rw [Finset.prod_insert hn]
    have hu := (Nat.mem_primeFactors.mp (hl (Finset.mem_insert_self t l))).1
    have hv : l⊆x.primeFactors := fun _ hi=>hl (Finset.mem_insert_of_mem hi)
    have hm : Nat.Coprime (fullPart x t) (∏ s∈l,fullPart x s) := by
      apply Nat.Coprime.pow_left
      apply hu.coprime_iff_not_dvd.mpr
      intro hh
      obtain ⟨s,hs,hg⟩ := ((Nat.prime_iff.mp hu).dvd_finsetProd_iff _).mp hh
      have ht := hu.dvd_of_dvd_pow hg
      exact hn (((Nat.prime_dvd_prime_iff_eq hu (Nat.mem_primeFactors.mp (hv hs)).1).mp ht).symm ▸ hs)
    exact hm.mul_dvd_of_dvd_of_dvd (hd t (Finset.mem_insert_self ..))
      (ih hv fun _ hi=>hd _ (Finset.mem_insert_of_mem hi))

def cutPrivate (x : Nat) (D C : Nat → Nat) (l e : Finset Nat) (r : Nat) :=
  cutLost x D C l e (l.erase r) e

theorem CutMin.row (h : CutMin x b D C W V l e) (hr : r∈l) :
    W r<∏ t∈cutPrivate x D C l e r,fullPart x t := by
  have hh := h.lost (Finset.erase_subset r l) (Finset.Subset.refl e)
    (Nat.add_lt_add_right (Finset.card_lt_card (Finset.erase_ssubset hr)) e.card)
  have he : l \ l.erase r={r} := by
    ext t
    simp
    grind
  simpa [cutPrivate,he] using hh

theorem cut_private_mem (ht : t∈cutPrivate x D C l e r) :
    t∈x.primeFactors ∧ fullPart x t∣l.lcm D ∧ fullPart x t∣e.lcm C ∧
      ¬fullPart x t∣(l.erase r).lcm D := by
  obtain ⟨hu,hv⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨hw,h₁,h₂⟩ := Finset.mem_filter.mp hu
  exact ⟨hw,h₁,h₂,fun h=>hv (Finset.mem_filter.mpr ⟨hw,h,h₂⟩)⟩

end A211384Rounding
#print axioms A211384Rounding.fullPart_prod_dvd
#print axioms A211384Rounding.CutMin.row
#print axioms A211384Rounding.cut_private_mem
