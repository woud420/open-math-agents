import A211384Track22FiniteSpanProjectStar

/-!
# Every odd divisor has at most one neighboring odd divisor
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat} {l : Finset Nat}

theorem SpanStar.price (h : SpanStar z p r s) (hz : 27≤z) (hc : SpanCeiling z 3)
    (hl : SpanSheet z l) (hp : Prior n) (hn : z≤n) (he : a (2*z)=modulus (2*z))
    (ha : ¬(p=3 ∧ r=5 ∨ p=5 ∧ r=3)) : Q 2 z*7^2≤a (z-1)^2 := by
  obtain ⟨i,hi⟩ := h.1.1.dvd
  obtain ⟨j,hj⟩ := h.1.2.1.dvd
  have hp' := h.1.2.2.1
  have hr' := h.1.2.2.2.1
  have hi' := (hl.1 _).mpr ⟨p,h.1.1.prime,by omega,hi⟩
  have hj' := (hl.1 _).mpr ⟨r,h.1.2.1.prime,by omega,hj⟩
  have hi'' := (hl.2 _ hi').1
  have hj'' := (hl.2 _ hj').1
  have hu : j≠i := fun e=>h.1.2.2.2.2.1
    (Nat.mul_right_cancel (by omega : 0< i) (by rw [←hi,← e,←hj]))
  have hb : Q 2 i*(Q 2 j*7)≤a (z-1) := by
    by_cases hh : j< i
    · exact h.1.price hp hz hn hi hj hj'' ha hh
    rw [Nat.mul_left_comm]
    exact h.1.symm.price hp hz hn hj hi hi'' (by omega) (by omega)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (hl.quot hz he))
  rw [←Finset.mul_prod_erase _ _ hi',←Finset.mul_prod_erase _ _
    (Finset.mem_erase.mpr ⟨hu,hj'⟩),Nat.pow_two,Nat.pow_two]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul hb (h.chain hz hc hl hi hj))

theorem SpanDrop.ceiling (h : SpanDrop q z (a (z-1))) (hq : 8*z≤q)
    (hs : SmallFour z) (he : a (2*z)=modulus (2*z)) :
    SpanCeiling z 2 := by
  obtain ⟨l,hl⟩ := span_project_sheet h.2.1 hs
  have hc : SpanCeiling z 3 := by
    intro p hp e hh
    exact h.neighbors hq hl he (h.three hq hl he) (by decide) hp hh
  have h₂ : SpanWidth l 2 ∨ ∃ p r s, SpanStar z p r s := by
    by_cases hw : SpanWidth l 2
    · exact .inl hw
    obtain ⟨e,hh,ha⟩ := hl.packet h.2.1 hw
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0<e.card)
    have := Finset.card_erase_add_one hp
    obtain ⟨r,hr,s,hu,ht⟩ := Finset.one_lt_card.mp (by omega : 1<(e.erase p).card)
    obtain ⟨hr,hr'⟩ := Finset.mem_erase.mp hr
    obtain ⟨hu,hu'⟩ := Finset.mem_erase.mp hu
    exact .inr ⟨p,r,s,hh.friend hp hr' hr.symm,hh.friend hp hu' hu.symm,ht⟩
  have h₀ : Q 2 z*7^2≤a (z-1)^2 := by
    rcases h₂ with hw|⟨p,r,s,ht⟩
    · exact hl.price h.2.1 hw he
    obtain ⟨r',s',ht',ha⟩ := ht.choose
    have hn := Nat.le_mul_of_pos_left z (by have := h.1.pair.right.large;omega : 0<2*q)
    exact ht'.price h.2.1 hc hl h.1.before hn he ha
  exact fun _ hp _ hh=>h.price_neighbors hq h₀ (by decide) hp hh

end A211384Rounding
#print axioms A211384Rounding.SpanStar.price
#print axioms A211384Rounding.SpanDrop.ceiling
