import A211384Track22FiniteSpanProjectCeiling

/-!
# Selecting a deletion for an odd shift
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat} {l : Finset Nat}

theorem SpanCeiling.unique (h : SpanCeiling z 2) (h₁ : SpanFriend z p r)
    (h₂ : SpanFriend z t u) : t=p ∧ u=r ∨ t=r ∧ u=p := by
  by_cases ht : t=p
  · left
    refine ⟨ht,?_⟩
    subst t
    exact Classical.byContradiction (h.second h₁.start h₂.neighbor h₁.neighbor)
  by_cases hr : t=r
  · right
    refine ⟨hr,?_⟩
    subst t
    exact Classical.byContradiction (h.second h₂.start h₂.neighbor h₁.symm.neighbor)
  by_cases hu : u=p
  · subst u
    exact False.elim (h.second h₁.start h₂.symm.neighbor h₁.neighbor hr)
  exact False.elim (h.pair h₁ h₂ ht hr hu)

theorem SpanSheet.close (h : SpanSheet z l) (hz : 27≤z)
    (he : a (2*z)=modulus (2*z)) (hh : a (z-1)<2*(Q 2 z+1)) :
    ∃ p r, SpanFriend z p r ∧ p<r := by
  by_contra! hn
  have h₁ : ∀ i∈l, ∀ j∈l, i<j → 2*i≤j := by
    intro i hi j hj hl
    by_contra! ha
    obtain ⟨p,r,hf,_,_⟩ := span_sheet_friend hz ((h.1 _).mp hi) ((h.1 _).mp hj) hl ha
    have := hn _ _ hf
    have := hn _ _ hf.symm
    have := hf.2.2.2.2.1
    omega
  have h₂ := Nat.le_trans (Nat.mul_le_mul (h.quot hz he) (by decide : 7≤a 6))
    (span_project_chain h.2 h₁ (by omega))
  have := above (by omega : 1<z-1)
  omega

theorem SpanCeiling.without (h : SpanCeiling z 2) (hf : SpanFriend z p r)
    (hz : 27≤z) (hl : SpanSheet z l) (hi : z=p*x) :
    ∀ i∈l.erase x, ∀ j∈l.erase x, i<j → 2*i≤j := by
  intro i hi' j hj hu
  by_contra! hh
  obtain ⟨hi',hi''⟩ := Finset.mem_erase.mp hi'
  obtain ⟨hj,hj'⟩ := Finset.mem_erase.mp hj
  obtain ⟨t,u,hf',ht,hu'⟩ := span_sheet_friend hz ((hl.1 _).mp hi'') ((hl.1 _).mp hj') hu hh
  have hp' := hf.2.2.1
  rcases h.unique hf hf' with ⟨e,_⟩|⟨_,e⟩
  · exact hi' (Nat.mul_left_cancel (by omega : 0<p) (by rw [←hi,←e,←ht]))
  exact hj (Nat.mul_left_cancel (by omega : 0<p) (by rw [←hi,←e,←hu']))

def SpanShiftable (p : Nat) := ∃ m, 0<m ∧ ¬2∣m ∧ 2*p≤5*m ∧ 2*m<p

theorem span_project_shiftable (hp : IsPrime p) (hu : 7≤p) (he : p≠13) :
    SpanShiftable p := by
  by_cases hh : 20≤p
  · exact ⟨2*((p+2)/5)+1,by omega⟩
  have := lane_small_prime hp (by omega)
  rcases (by omega : p=7 ∨ p=11 ∨ p=17 ∨ p=19) with rfl|rfl|rfl|rfl
  · exact ⟨3,by decide⟩
  · exact ⟨5,by decide⟩
  · exact ⟨7,by decide⟩
  exact ⟨9,by decide⟩

end A211384Rounding
#print axioms A211384Rounding.SpanCeiling.unique
#print axioms A211384Rounding.SpanSheet.close
#print axioms A211384Rounding.SpanCeiling.without
#print axioms A211384Rounding.span_project_shiftable
