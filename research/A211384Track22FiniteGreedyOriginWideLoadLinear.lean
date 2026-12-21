import A211384Track22FiniteGreedyOriginWideLoadImage

/-!
# One disjoint collision pair per four eligible deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L T K : Finset Nat}

theorem OriginRowFrame.rest (o : OriginRowFrame p z u 14 L) (h : Peak p p z)
    (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hr : ∀ r∈K,1<r ∧ r∣z ∧ 2*p+1≤r*r)
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hL : L=K.image (fun r=>p*p*z/r))
    (hl : 2*T.card+2<L.card)
    (hb : 4*(Nat.lcmUpto b^((p*p*z).log2+1))^3≤a (z-1)) :
    ∃ x y,x∉T ∧ y∉T ∧ OriginRowLink (p*p*z) b x y := by
  have hc := origin_load_good hz (o.total h hr he hL T) hl
  obtain ⟨r,h₁,s,h₂,t,h₃,hrs,hrt,hst⟩ := Finset.two_lt_card.mp hc
  obtain ⟨hr,h₁⟩ := Finset.mem_filter.mp h₁
  obtain ⟨hv,h₂⟩ := Finset.mem_filter.mp h₂
  obtain ⟨hw,h₃⟩ := Finset.mem_filter.mp h₃
  rcases o.heavy h hz hs hf hh hr hv hw hrs hrt hst h₁ h₂ h₃ hb with ha|ha|ha
  · exact ha.more (o.row r hr) (o.row s hv)
  · exact ha.more (o.row r hr) (o.row t hw)
  exact ha.more (o.row s hv) (o.row t hw)

theorem OriginRowFrame.linear (o : OriginRowFrame p z u 14 L) (h : Peak p p z)
    (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hr : ∀ r∈K,1<r ∧ r∣z ∧ 2*p+1≤r*r)
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hL : L=K.image (fun r=>p*p*z/r)) (hl : 4*k≤L.card+1)
    (hb : 4*(Nat.lcmUpto b^((p*p*z).log2+1))^3≤a (z-1)) :
    ∃ T,OriginRowPack (p*p*z) b k T := by
  induction k with
  | zero => exact ⟨∅,.nil⟩
  | succ k ih =>
    obtain ⟨T,hT⟩ := ih (by omega)
    have hc := hT.card
    obtain ⟨x,y,hx,hy,hxy⟩ := o.rest (T:=T) h hz hs hf hh hr he hL (by omega) hb
    exact ⟨_,hT.more hx hy hxy⟩

end A211384Rounding
#print axioms A211384Rounding.OriginRowFrame.rest
#print axioms A211384Rounding.OriginRowFrame.linear
