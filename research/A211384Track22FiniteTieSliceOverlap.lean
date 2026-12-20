import A211384Track22FiniteTieSliceLeast

/-!
# A minimal family covering every large multiplier contributing to an earlier modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def TieModActive (p x b i : Nat) :=
  0< i ∧ i<x ∧ i∣x ∧ ¬a (p*i)∣a x ∧ ¬multiplier (p*i)∣b

def TieModHits (p x b : Nat) (l : List Nat) :=
  ∀ i, TieModActive p x b i → ∃ d∈l, i∣d

structure TieModMinimal (p x b : Nat) (l : List Nat) : Prop where
  sorted : l.Pairwise (· > ·)
  deleted : ∀ d∈l, Removed p x d
  hits : TieModHits p x b l
  least : ∀ m : List Nat, m.Pairwise (· > ·) →
    (∀ d∈m, Removed p x d) → TieModHits p x b m → l.length≤m.length

theorem TieModActive.delete (h : TieModActive p x b i) :
    ∃ d, Removed p x d ∧ i∣d := by
  obtain ⟨r,d,hr,he,hi⟩ := prime_deletion h.2.1 h.2.2.1
  refine ⟨d,⟨r,hr,?_,he⟩,hi⟩
  intro hv
  subst r
  exact h.2.2.2.1 (divides (by rw [he];exact Nat.mul_dvd_mul_left _ hi))

theorem tie_mod_minimal_exists (hx : 0<x) (p b : Nat) : ∃ l, TieModMinimal p x b l := by
  let R := fun i => ∃ l : List Nat, l.length=i ∧ l.Pairwise (· > ·) ∧
    (∀ d∈l, Removed p x d) ∧ TieModHits p x b l
  obtain ⟨l,ho,hl⟩ := span_removals (p:=p) hx
  have he : ∃ i, R i := by
    refine ⟨_,l,rfl,ho,fun _ hd=>(hl _).mp hd,?_⟩
    intro i hi
    obtain ⟨d,hd,hv⟩ := hi.delete
    exact ⟨d,(hl _).mpr hd,hv⟩
  obtain ⟨_,⟨m,rfl,h₁,h₂,h₃⟩,h₄⟩ := least_of_exists he
  exact ⟨m,h₁,h₂,h₃,fun w hw hv hc=>Nat.le_of_not_lt (fun hh=>
    h₄ _ hh ⟨w,rfl,hw,hv,hc⟩)⟩

theorem TieModMinimal.unique (h : TieModMinimal p x b l) (hd : d∈l) :
    ∃ i, TieModActive p x b i ∧ i∣d ∧ ∀ j∈l, j≠d → ¬i∣j := by
  have hh : ¬TieModHits p x b (l.filter (· != d)) := by
    intro hc
    exact Nat.not_lt_of_le (h.least _ (h.sorted.filter _) (fun j hj=>
      h.deleted j (List.mem_filter.mp hj).1) hc) (tie_filter_short hd)
  unfold TieModHits at hh
  push Not at hh
  obtain ⟨i,hi,hv⟩ := hh
  have hu : ∀ j∈l, j≠d → ¬i∣j := fun j hj he=>hv j (List.mem_filter.mpr ⟨hj,by simp [he]⟩)
  obtain ⟨j,hj,he⟩ := h.hits i hi
  have ht : j=d := Classical.byContradiction fun h' => hu j hj h' he
  exact ⟨i,hi,ht ▸ he,hu⟩

end A211384Rounding
#print axioms A211384Rounding.TieModActive.delete
#print axioms A211384Rounding.tie_mod_minimal_exists
#print axioms A211384Rounding.TieModMinimal.unique
