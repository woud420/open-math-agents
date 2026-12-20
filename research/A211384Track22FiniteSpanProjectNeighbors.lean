import A211384Track22FiniteSpanProjectCover

/-!
# Bounding the number of odd divisors between half and double a center
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i j z : Nat} {l e : Finset Nat}

def SpanOddDiv (z r : Nat) := 1<r ∧ ¬2∣r ∧ r∣z

theorem SpanOddDiv.point (h : SpanOddDiv z r) (hz : 0<z) : SpanPoint z (z/r) := by
  obtain ⟨hr,ho,hd⟩ := h
  have he := Nat.mul_div_cancel' hd
  have h₀ := Nat.pos_of_mul_pos_left (by omega : 0<r*(z/r))
  exact ⟨h₀,by have := lt_index hr h₀;omega,r,hr,ho,he.symm⟩

theorem SpanPoint.disjoint (hi : SpanPoint z i) (hj : SpanPoint z j) : i≠2*j := by
  obtain ⟨_,_,r,_,_,hr⟩ := hi
  obtain ⟨hj,_,s,_,ho,hs⟩ := hj
  intro he
  have hh : s=r*2 := Nat.mul_right_cancel hj (by rw [←hs,Nat.mul_assoc,←he,←hr])
  exact ho ⟨r,by rw [hh,Nat.mul_comm]⟩

def spanProjIndex (i j : Nat) := if i<j then j else 2*j

theorem span_proj_inj (h₁ : SpanPoint z i) (h₂ : SpanPoint z j)
    (hh : spanProjIndex x i=spanProjIndex x j) : i=j := by
  unfold spanProjIndex at hh
  have := h₁.disjoint h₂
  have := h₂.disjoint h₁
  split at hh <;> split at hh <;> omega

theorem SpanDrop.neighbors (h : SpanDrop q z (a (z-1))) (hq : 8*z≤q)
    (hl : SpanSheet z l) (he : a (2*z)=modulus (2*z))
    (hw : SpanWidth l k) (hk : 0<k) (hr : SpanOddDiv z r)
    (hp : ∀ s∈e, SpanOddDiv z s ∧ s≠r ∧ s<2*r ∧ r<2*s) :
    e.card<k := by
  have hz := h.2.1
  let i := z/r
  let f := fun s=>spanProjIndex i (z/s)
  have hi : SpanPoint z i := hr.point (by omega)
  have hf : Set.InjOn f e := by
    intro s hs t ht hh
    have h₀ := (hp s hs).1
    have h₁ := (hp t ht).1
    have h₂ := span_proj_inj (h₀.point (by omega)) (h₁.point (by omega)) hh
    exact Nat.mul_right_cancel (h₁.point (by omega)).1 (by rw [← h₂,Nat.mul_div_cancel' h₀.2.2,
      h₂,Nat.mul_div_cancel' h₁.2.2])
  have ha : ∀ j∈e.image f, (SpanPoint z j ∨ ∃ r, SpanPoint z r ∧ j=2*r) ∧ i<j ∧ j<2*i := by
    intro j hj
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hd,hs',hr',hr''⟩ := hp _ hs
    have hj := hd.point (by omega)
    have h₁ := Nat.mul_div_cancel' hd.2.2
    have h₂ : r*i=z := Nat.mul_div_cancel' hr.2.2
    have h₃ : z/s≠i := by
      intro hh
      exact hs' (Nat.mul_right_cancel hi.1 (by rw [←hh,h₁,hh,h₂]))
    have h₄ : i<2*(z/s) := Nat.lt_of_mul_lt_mul_left (a:=s)
      (by have h₆:=Nat.mul_lt_mul_of_pos_right hr' hi.1;rw [Nat.mul_assoc 2 r,h₂] at h₆;rw [Nat.mul_left_comm s 2,h₁];exact h₆)
    have h₅ : z/s<2*i := Nat.lt_of_mul_lt_mul_left (a:=r)
      (by have h₆:=Nat.mul_lt_mul_of_pos_right hr'' hj.1;rw [Nat.mul_assoc 2 s,h₁] at h₆;rw [Nat.mul_left_comm r 2,h₂];exact h₆)
    unfold f spanProjIndex
    split
    · exact ⟨.inl hj,by omega,by omega⟩
    exact ⟨.inr ⟨_,hj,rfl⟩,by omega,by omega⟩
  have h₀ := hi.1
  have h₁ := h.cover hq ha (by omega)
  rw [Finset.card_image_of_injOn hf] at h₁
  apply h.room hl he hw hk
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by omega : 0<q) h₀))
  rw [Nat.mul_assoc]
  apply Nat.le_trans h₁
  apply Nat.mul_le_mul_left
  have h₂ := term_mono (Nat.sub_le (q*(2*i)) (2*z))
  rw [Nat.mul_left_comm q 2,←quot] at h₂
  rw [Nat.mul_left_comm q 2]
  exact Nat.le_trans h₂ (Nat.mul_le_mul_right _ (h.low hi))

end A211384Rounding
#print axioms A211384Rounding.SpanOddDiv.point
#print axioms A211384Rounding.SpanPoint.disjoint
#print axioms A211384Rounding.span_proj_inj
#print axioms A211384Rounding.SpanDrop.neighbors
