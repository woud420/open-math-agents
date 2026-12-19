import A211384Track22ResidueTree

/-!
# Five prime factors above a fixed threshold, counting repetitions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l : List Nat}

def residueOrder (p q : Nat) : Bool := decide (p%15≤q%15)

theorem residues_sorted (l : List Nat) :
    ((l.mergeSort residueOrder).map (· % 15)).Pairwise (· ≤ ·) := by
  apply List.pairwise_map.mpr
  have hu : ∀ a b c, residueOrder a b=true → residueOrder b c=true →
      residueOrder a c=true := by simp only [residueOrder,decide_eq_true_eq];intros;omega
  have hv : ∀ a b, (residueOrder a b || residueOrder b a)=true := by
    simp only [residueOrder,Bool.or_eq_true,decide_eq_true_eq];intros;omega
  simpa [residueOrder] using List.pairwise_mergeSort hu hv l

theorem residue_ending (hs : l ⊆ units15) (hc : clear15 l) (ht : l.Pairwise (· ≤ ·)) :
    l.length≤5 ∧ (l.length=5 → maximal15 l=true) := by
  have hh (p) (hp : p∈l) : p≤14 := by
    have := hs hp
    simp [units15] at this
    omega
  constructor
  · apply Nat.le_of_not_lt
    intro he
    have hx := List.take_sublist 6 l
    have hu := residueTree_valid (s:=l.take 6) six_impossible
      (by rw [List.length_take];omega) (fun _ hp => hs (hx.subset hp)) (ht.sublist hx)
      (fun _ hp => hh _ (hx.subset hp)) (by
        rw [List.append_nil]
        exact fun s h => hc s (h.trans hx))
    contradiction
  intro he
  simpa using residueTree_valid five_types he hs ht hh (by simpa using hc)

theorem AboveTwo.five_large (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n x l, OddBand n b x → PrimesOver l t → l.prod∣x →
      l.length≤5 ∧ (l.length=5 → maximal15 ((l.mergeSort residueOrder).map (· % 15))=true) := by
  obtain ⟨t,ht⟩ := hg.residues b
  refine ⟨t,?_⟩
  intro n x l h hs hd
  have hh := List.mergeSort_perm l residueOrder
  obtain ⟨hu,hv⟩ := ht n x _ h (fun p hp => hs p (hh.mem_iff.mp hp))
    (by rw [list_perm_product hh];exact hd)
  simpa only [List.length_map,List.length_mergeSort] using
    residue_ending hu hv (residues_sorted l)

end A211384Rounding
#print axioms A211384Rounding.residues_sorted
#print axioms A211384Rounding.residue_ending
#print axioms A211384Rounding.AboveTwo.five_large
