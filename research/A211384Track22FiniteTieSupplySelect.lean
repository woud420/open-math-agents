import A211384Track22FiniteTieSupplyGrowth

/-!
# Selecting incomparable greedy sources after excluding any two deletion rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieStrongHits (p x b k : Nat) (l : List Nat) :=
  ∀ i, TieStrong p x b k i → ∃ d∈l, i∣d

def TieStrongSelect (p x b k : Nat) (l : List Nat) :=
  l.Pairwise (· > ·) ∧ (∀ d∈l, Removed p x d) ∧ TieStrongHits p x b k l

theorem TieStrong.delete (h : TieStrong p x b k i) (hp : 1<p) (hb : 0<b) :
    ∃ d, Removed p x d ∧ i∣d := by
  obtain ⟨⟨hi,hv,ht,hh,hu,_⟩,_⟩ := h
  have hl := Nat.mul_le_mul_right i hp
  exact TieModActive.delete (b:=1) (p:=p) (x:=x) (i:=i)
    ⟨by omega,by omega,hv,hh,fun he=>by
      have := Nat.eq_one_of_dvd_one he
      omega⟩

theorem tie_strong_select (hp : 1<p) (hx : 0<x) (hb : 0<b) (k : Nat) :
    ∃ l, TieStrongSelect p x b k l ∧
      ∀ d∈l, ∃ i, TieStrong p x b k i ∧ i∣d ∧ ∀ j∈l, j≠d → ¬i∣j := by
  let R := fun i=>∃ l : List Nat, l.length=i ∧ TieStrongSelect p x b k l
  obtain ⟨l,ho,hl⟩ := span_removals (p:=p) hx
  have he : ∃ i, R i := by
    refine ⟨_,l,rfl,ho,fun _ hd=>(hl _).mp hd,?_⟩
    intro i hi
    obtain ⟨d,hd,hv⟩ := hi.delete hp hb
    exact ⟨d,(hl _).mpr hd,hv⟩
  obtain ⟨_,⟨m,rfl,hm⟩,ht⟩ := least_of_exists he
  refine ⟨m,hm,?_⟩
  intro d hd
  have hh : ¬TieStrongHits p x b k (m.filter (· != d)) := by
    intro hc
    exact ht _ (tie_filter_short hd) ⟨_,rfl,hm.1.filter _,fun _ hi=>
      hm.2.1 _ (List.mem_filter.mp hi).1,hc⟩
  unfold TieStrongHits at hh
  push Not at hh
  obtain ⟨i,hi,hv⟩ := hh
  have hu : ∀ j∈m, j≠d → ¬i∣j := fun j hj he=>hv j (List.mem_filter.mpr ⟨hj,by simp [he]⟩)
  obtain ⟨j,hj,he⟩ := hm.2.2 i hi
  have ht : j=d := Classical.byContradiction fun h' => hu j hj h' he
  exact ⟨i,hi,ht ▸ he,hu⟩

end A211384Rounding
#print axioms A211384Rounding.TieStrong.delete
#print axioms A211384Rounding.tie_strong_select
