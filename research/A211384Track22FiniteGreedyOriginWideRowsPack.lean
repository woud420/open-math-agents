import A211384Track22FiniteGreedyOriginWideRowsMore

/-!
# Pairwise disjoint earlier collisions in the greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

inductive OriginRowPack (n b : Nat) : Nat → Finset Nat → Prop
  | nil : OriginRowPack n b 0 ∅
  | more {k x y : Nat} {T : Finset Nat} (prev : OriginRowPack n b k T)
    (hx : x∉T) (hy : y∉T) (hl : OriginRowLink n b x y) :
    OriginRowPack n b (k+1) (insert x (insert y T))

variable {L T : Finset Nat}

theorem OriginRowPack.card (h : OriginRowPack n b k T) : T.card=2*k := by
  induction h with
  | nil => simp
  | @more k x y T _ hx hy hl ih =>
    have he : x≠y := fun h=>hl.2.2.2.2.2.2.1 (dvd_of_eq h)
    rw [Finset.card_insert_of_notMem (by simp [he,hx]),Finset.card_insert_of_notMem hy,ih]
    omega

theorem OriginRowPack.members (h : OriginRowPack n b k T) (hx : x∈T) :
    0<x ∧ x<n ∧ x∣n ∧ OriginSharedForeign n x b := by
  induction h with
  | nil => simp at hx
  | @more k u v T _ _ _ hl ih =>
    obtain ⟨hu,hu',hu₀,hv,hv',hv₀,he,hf,t,w,ht,hw,hb,ha,hc⟩ := hl
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨hu,hu',hu₀,v,t,w,⟨hv,hv₀,hf,he⟩,ht,hw,hb,hc,ha⟩
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨hv,hv',hv₀,u,t,w,⟨hu,hu₀,he,hf⟩,ht,hw,hb,ha,hc⟩
    exact ih hx

theorem OriginRowFrame.pack (o : OriginRowFrame p z u i L) (h : Peak p p z)
    (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hl : 4*k≤L.card+1) (ht : 2*k≤ i+2)
    (hb : 4*(Nat.lcmUpto b^((p*p*z).log2+1))^3≤a (z-1)) :
    ∃ T,OriginRowPack (p*p*z) b k T := by
  induction k with
  | zero => exact ⟨∅,.nil⟩
  | succ k ih =>
    obtain ⟨T,hT⟩ := ih (by omega) (by omega)
    have hc := hT.card
    obtain ⟨x,y,hx,hy,hxy⟩ := o.more (T:=T) h hz hs hf hh (by omega) (by omega) hb
    exact ⟨_,hT.more hx hy hxy⟩

end A211384Rounding
#print axioms A211384Rounding.OriginRowPack.card
#print axioms A211384Rounding.OriginRowPack.members
#print axioms A211384Rounding.OriginRowFrame.pack
