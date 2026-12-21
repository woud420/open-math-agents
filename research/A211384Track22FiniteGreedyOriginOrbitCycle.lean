import A211384Track22FiniteGreedyOriginOrbitWitness

/-!
# A cycle of earlier restrictions carries pairwise coprime large demands
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {D f : Nat→Nat} {l e : Finset Nat}

def OriginOrbitClosed (H : Nat→Nat→Prop) (l : Finset Nat) :=
  l.Nonempty ∧ ∀ i∈l,∃ j∈l,H i j

theorem origin_orbit_cycle {H : Nat→Nat→Prop} (hl : OriginOrbitClosed H l) :
    ∃ e⊆l,OriginOrbitClosed H e ∧ (∀ j∈e,∃ i∈e,H i j) ∧
      ∀ g⊆e,g.Nonempty → g≠e → ∃ i∈g,∀ j,H i j → j∉g := by
  classical
  let L := l.powerset.filter (OriginOrbitClosed H)
  have he : L.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),hl⟩⟩
  obtain ⟨e,he,hm⟩ := Finset.exists_min_image L Finset.card he
  have hs := Finset.mem_powerset.mp (Finset.mem_filter.mp he).1
  have hv := (Finset.mem_filter.mp he).2
  have hc : ∀ g⊆e,OriginOrbitClosed H g → g=e := by
    intro g hg hh
    exact Finset.eq_of_subset_of_card_le hg (hm g (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.trans hg hs),hh⟩))
  refine ⟨e,hs,hv,?_,?_⟩
  · let g := e.filter (fun j=>∃ i∈e,H i j)
    have hg : OriginOrbitClosed H g := by
      constructor
      · obtain ⟨i,hi⟩ := hv.1
        obtain ⟨j,hj,hh⟩ := hv.2 i hi
        exact ⟨j,Finset.mem_filter.mpr ⟨hj,i,hi,hh⟩⟩
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).1
      obtain ⟨j,hj,hh⟩ := hv.2 i hi'
      exact ⟨j,Finset.mem_filter.mpr ⟨hj,i,hi',hh⟩,hh⟩
    intro j hj
    have hh : j∈g := (hc g (Finset.filter_subset ..) hg).symm ▸ hj
    exact (Finset.mem_filter.mp hh).2
  intro g hg hh hn
  by_contra! h
  exact hn (hc g hg ⟨hh,fun i hi=>by
    obtain ⟨j,hj,hv⟩ := h i hi
    exact ⟨j,hv,hj⟩⟩)

def OriginOrbitTrace (D f : Nat→Nat) (p z : Nat) (l : Finset Nat) :=
  l⊆originCaps p z ∧ 2≤l.card ∧
    (∀ j∈l,∃ i∈l,OriginOrbitStep D f p z i j) ∧
    (∀ g⊆l,g.Nonempty → g≠l → ∃ i∈g,∃ j∈l,j∉g ∧ OriginOrbitStep D f p z i j) ∧
    (∀ j∈l,∀ k∈l,j≠k → ∀ i r,Nat.Coprime (originOrbitTicket p z i j f)
      (originOrbitTicket p z r k f))

theorem Peak.origin_orbit_trace (h : Peak p p z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hu : 72≤jointBits z)
    (hd : OriginStrip D (Nat.lcmUpto (originRateCut z))) :
    ∃ f l,OriginOrbitMap p z f ∧ OriginOrbitTrace D f p z l := by
  have he : (originCaps p z).Nonempty := Finset.card_pos.mp
    (lt_of_lt_of_le (by decide : 0<2) (h.origin_caps_two (by omega) hn hs hf))
  obtain ⟨f,hm⟩ := origin_orbit_map p z he
  have hl : OriginOrbitClosed (OriginOrbitStep D f p z) (originCaps p z) := by
    refine ⟨he,fun i hi=>?_⟩
    obtain ⟨j,hj⟩ := h.origin_orbit_step hz hn hs hf hh hu hd hm hi
    exact ⟨j,hj.1,hj⟩
  obtain ⟨e,he',hv,hw,hg⟩ := origin_orbit_cycle hl
  refine ⟨f,e,hm,he',?_,hw,?_,fun _ _ _ _ hj _ _=>origin_orbit_part_coprime f hj _ _⟩
  · obtain ⟨i,hi⟩ := hv.1
    obtain ⟨j,hj,hr⟩ := hv.2 i hi
    exact Finset.one_lt_card.mpr ⟨j,hj,i,hi,hr.2.1⟩
  intro g hs' hn' hx
  obtain ⟨i,hi,hd'⟩ := hg g hs' hn' hx
  obtain ⟨j,hj,hr⟩ := hv.2 i (hs' hi)
  exact ⟨i,hi,j,hj,hd' j hr,hr⟩

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_cycle
#print axioms A211384Rounding.Peak.origin_orbit_trace
