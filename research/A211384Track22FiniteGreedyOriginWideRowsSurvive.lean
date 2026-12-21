import A211384Track22FiniteGreedyOriginWideRowsForce

/-!
# Removing rows charged by excluded indices at least z
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L T : Finset Nat}

theorem OriginRowFrame.large (o : OriginRowFrame p z u i L) (d : Nat) :
    (L.filter (fun r=>z≤d ∧ d∣r)).card≤2 := by
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨r,hr,s,hs,t,ht,hrs,hrt,hst⟩ := Finset.two_lt_card.mp h
  obtain ⟨hr,hd,h₁⟩ := Finset.mem_filter.mp hr
  obtain ⟨hs,_,h₂⟩ := Finset.mem_filter.mp hs
  obtain ⟨ht,_,h₃⟩ := Finset.mem_filter.mp ht
  have h₄ := o.three r hr s hs t ht hrs hrt hst
  have hg := Nat.gcd_pos_of_pos_left t (Nat.gcd_pos_of_pos_left s (o.row r hr).1)
  exact Nat.not_le_of_gt h₄ (le_trans hd (Nat.le_of_dvd hg
    (Nat.dvd_gcd (Nat.dvd_gcd h₁ h₂) h₃)))

theorem OriginRowFrame.clear (o : OriginRowFrame p z u i L)
    (hl : 2*T.card+2<L.card) :
    ∃ r∈L,∃ s∈L,∃ t∈L,r≠s ∧ r≠t ∧ s≠t ∧ OriginRowClear z T r ∧
      OriginRowClear z T s ∧ OriginRowClear z T t := by
  let f := fun d=>L.filter (fun r=>z≤d ∧ d∣r)
  let U := T.biUnion f
  have hv : U.card≤T.card*2 := by
    apply le_trans Finset.card_biUnion_le
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul T (fun d=>(f d).card) 2
      (fun d _=>o.large d)
  have h₁ : 2<(L \ U).card := by
    have := Finset.card_le_card_sdiff_add_card (s:=L) (t:=U)
    omega
  have h₂ {r : Nat} (hr : r∈L \ U) : OriginRowClear z T r := by
    obtain ⟨hr,hn⟩ := Finset.mem_sdiff.mp hr
    intro d hd he
    exact Nat.lt_of_not_ge (fun h=>hn (Finset.mem_biUnion.mpr
      ⟨d,hd,Finset.mem_filter.mpr ⟨hr,h,he⟩⟩))
  obtain ⟨r,hr,s,hs,t,ht,hrs,hrt,hst⟩ := Finset.two_lt_card.mp h₁
  exact ⟨r,Finset.sdiff_subset hr,s,Finset.sdiff_subset hs,t,Finset.sdiff_subset ht,
    hrs,hrt,hst,h₂ hr,h₂ hs,h₂ ht⟩

end A211384Rounding
#print axioms A211384Rounding.OriginRowFrame.large
#print axioms A211384Rounding.OriginRowFrame.clear
