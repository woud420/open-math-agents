import A211384Track22FiniteTieSliceChain

/-!
# A minimal cover of the multipliers outside a fixed finite range
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def TieActive (p q x b i : Nat) :=
  0< i ∧ i<x ∧ i∣x ∧ ¬a (p*i)∣K p (q*x)*a x ∧ ¬multiplier (p*i)∣b

def TieHits (p q x b : Nat) (l : List Nat) :=
  ∀ i, TieActive p q x b i → ∃ d∈l, i∣d

structure TieMinimal (p q x b : Nat) (l : List Nat) : Prop where
  sorted : l.Pairwise (· > ·)
  deleted : ∀ d∈l, Removed p x d
  hits : TieHits p q x b l
  least : ∀ m : List Nat, m.Pairwise (· > ·) →
    (∀ d∈m, Removed p x d) → TieHits p q x b m → l.length≤m.length

theorem TieActive.delete (h : TieActive p q x b i) :
    ∃ d, Removed p x d ∧ i∣d := by
  obtain ⟨r,d,hr,he,hi⟩ := prime_deletion h.2.1 h.2.2.1
  refine ⟨d,⟨r,hr,?_,he⟩,hi⟩
  intro hv
  subst r
  exact h.2.2.2.1 (Nat.dvd_trans (divides (by rw [he];exact Nat.mul_dvd_mul_left _ hi))
    (Nat.dvd_mul_left ..))

theorem tie_minimal_exists (hx : 0<x) (p q b : Nat) : ∃ l, TieMinimal p q x b l := by
  let R := fun i => ∃ l : List Nat, l.length=i ∧ l.Pairwise (· > ·) ∧
    (∀ d∈l, Removed p x d) ∧ TieHits p q x b l
  obtain ⟨l,ho,hl⟩ := span_removals (p:=p) hx
  have he : ∃ i, R i := by
    refine ⟨_,l,rfl,ho,fun _ hd=>(hl _).mp hd,?_⟩
    intro i hi
    obtain ⟨d,hd,hv⟩ := hi.delete
    exact ⟨d,(hl _).mpr hd,hv⟩
  obtain ⟨_,⟨m,rfl,h₁,h₂,h₃⟩,h₄⟩ := least_of_exists he
  exact ⟨m,h₁,h₂,h₃,fun w hw hv hc=>Nat.le_of_not_lt (fun hh=>
    h₄ _ hh ⟨w,rfl,hw,hv,hc⟩)⟩

theorem TieMinimal.unique (h : TieMinimal p q x b l) (hd : d∈l) :
    ∃ i, TieActive p q x b i ∧ i∣d ∧ ∀ j∈l, j≠d → ¬i∣j := by
  have hh : ¬TieHits p q x b (l.filter (· != d)) := by
    intro hc
    exact Nat.not_lt_of_le (h.least _ (h.sorted.filter _) (fun j hj=>
      h.deleted j (List.mem_filter.mp hj).1) hc) (tie_filter_short hd)
  unfold TieHits at hh
  push Not at hh
  obtain ⟨i,hi,hv⟩ := hh
  have hu : ∀ j∈l, j≠d → ¬i∣j := fun j hj he=>hv j (List.mem_filter.mpr ⟨hj,by simp [he]⟩)
  obtain ⟨j,hj,he⟩ := h.hits i hi
  have ht : j=d := Classical.byContradiction fun h' => hu j hj h' he
  exact ⟨i,hi,ht ▸ he,hu⟩

end A211384Rounding
#print axioms A211384Rounding.TieActive.delete
#print axioms A211384Rounding.tie_minimal_exists
#print axioms A211384Rounding.TieMinimal.unique
