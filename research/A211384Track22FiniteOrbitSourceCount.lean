import A211384Track22FiniteOrbitSourcePower

/-!
# Counting branches supplied by a single prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_source_count {S L : Finset Nat} (f : Nat → Nat)
    (hf : ∀ r∈L,f r∈S) (ht : S.card*k<L.card) :
    ∃ u∈S,k<(L.filter (fun r=>f r=u)).card := by
  by_contra! hn
  have he : (∑ u∈S,(L.filter (fun r=>f r=u)).card)=L.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Eq.trans _ (show (∑ _r∈L,1)=L.card by simp)
    exact Finset.sum_congr rfl fun r hr=>by simp [hf _ hr]
  have hh := Finset.sum_le_sum hn
  rw [he,Finset.sum_const,smul_eq_mul] at hh
  exact Nat.not_le_of_gt ht hh

end A211384Rounding
#print axioms A211384Rounding.orbit_source_count
