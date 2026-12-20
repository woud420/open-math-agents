import A211384Track22FiniteSpanProjectThree
import A211384Track22FiniteShareBinary

/-!
# Independent bounds on a product of deletions
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat} {l e : Finset Nat}

theorem SpanDrop.price_room (h : SpanDrop q z (a (z-1))) (h₀ : Q 2 z*7^k≤a (z-1)^k) (hk : 0<k)
    (hi : a (z-1)^m≤6^m*Q 2 z) : m<k := by
  have hz := h.2.1
  have hy : 7≤a (z-1) := by have := above (by omega : 1<z-1);omega
  have hc : 0<Q 2 z := q_pos (by decide) (by omega)
  by_contra! hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.pow_add,Nat.pow_add] at hi
  have h₁ := Nat.le_trans (Nat.mul_le_mul_right _ h₀) hi
  have h₂ := Nat.pow_le_pow_left (by omega : 6≤a (z-1)) j
  have h₃ := Nat.mul_le_mul_left (Q 2 z) (Nat.mul_le_mul_left (6^k) h₂)
  rw [Nat.mul_comm _ (Q ..)] at h₁
  rw [← Nat.mul_assoc _ _ (a (z-1)^j)] at h₃
  have h₄ := Nat.le_of_mul_le_mul_right (Nat.le_trans h₁ h₃) (Nat.pow_pos (by omega : 0<a (z-1)))
  exact Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_left h₄ hc)
    (Nat.pow_lt_pow_left (by decide : 6<7) (by omega : k≠0))

theorem SpanDrop.price_neighbors (h : SpanDrop q z (a (z-1))) (hq : 8*z≤q)
    (hprice : Q 2 z*7^k≤a (z-1)^k) (hk : 0<k) (hr : SpanOddDiv z r)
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
  apply h.price_room hprice hk
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by omega : 0<q) h₀))
  rw [Nat.mul_assoc]
  apply Nat.le_trans h₁
  apply Nat.mul_le_mul_left
  have h₂ := term_mono (Nat.sub_le (q*(2*i)) (2*z))
  rw [Nat.mul_left_comm q 2,←quot] at h₂
  rw [Nat.mul_left_comm q 2]
  exact Nat.le_trans h₂ (Nat.mul_le_mul_right _ (h.low hi))

theorem SpanSheet.quot (h : SpanSheet z l) (hz : 27≤z)
    (he : a (2*z)=modulus (2*z)) :
    Q 2 z≤∏ i∈l,Q 2 i := by
  have hi : Q 2 z∣∏ i∈l, Q 2 i := by
    apply Classical.byContradiction
    intro hn
    rw [reset_quotient he] at hn
    obtain ⟨r,i,hr,hp,hi,hg⟩ := factor_missing twoPrime (by omega : 0<z) hn
    exact hg (Nat.dvd_trans (residual_dvd ..) (Finset.dvd_prod_of_mem (Q 2)
      ((h.1 i).mpr ⟨r,hr,hp,hi⟩)))
  have hh : 0<∏ i∈l,Q 2 i := Finset.prod_pos (by
    intro i hi
    have := (h.2 i hi).1
    exact q_pos (by decide) (by omega))
  exact Nat.le_of_dvd hh hi

end A211384Rounding
#print axioms A211384Rounding.SpanDrop.price_room
#print axioms A211384Rounding.SpanDrop.price_neighbors
#print axioms A211384Rounding.SpanSheet.quot
