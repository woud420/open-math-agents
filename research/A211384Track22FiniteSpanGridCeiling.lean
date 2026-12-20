import A211384Track22FiniteSpanGridStar

/-!
# A local prohibition on a third neighboring divisor
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat} {l : Finset Nat}

theorem SpanGrid.star_price (h : SpanStar z p r s) (hz : 27≤z) (hc : SpanLocal z (B^2) 3)
    (hl : SpanGrid z B m l) (hp : Prior n) (hn : z≤n) (hp₀ : SpanActive z p l) (hr₀ : SpanActive z r l)
    (ha : ¬(p=3 ∧ r=5 ∨ p=5 ∧ r=3)) : Q 2 z*7^2≤a (z-1)^2 := by
  obtain ⟨i,hi',hi⟩ := hp₀
  obtain ⟨j,hj',hj⟩ := hr₀
  have hi'' := (hl.bound _ hi').1
  have hj'' := (hl.bound _ hj').1
  have h₀ := hl.floor
  have hu : j≠i := fun e=>h.1.2.2.2.2.1
    (Nat.mul_right_cancel (by omega : 0< i) (by rw [←hi,← e,←hj]))
  have hb : Q 2 i*(Q 2 j*7)≤a (z-1) := by
    by_cases hh : j< i
    · exact h.1.price hp hz hn hi hj (by omega) ha hh
    rw [Nat.mul_left_comm]
    exact h.1.symm.price hp hz hn hj hi (by omega) (by omega) (by omega)
  rw [Nat.pow_two,←Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ hl.paid)
  rw [←Finset.mul_prod_erase _ _ hi',←Finset.mul_prod_erase _ _
    (Finset.mem_erase.mpr ⟨hu,hj'⟩),Nat.pow_two]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul hb (SpanGrid.chain h hz hc hl hi' hi hj))


theorem SpanFall.ceiling (h : SpanFall q z) (hq : 24*(B^2)^2≤q)
    (hl : SpanGrid z B m l) : SpanLocal z (B^2) 2 := by
  have hc := h.local_bound hq (hl.price (h.three hq hl) (by decide)) (by decide)
  apply h.local_bound hq _ (by decide)
  by_cases hw : SpanWidth l 2
  · exact hl.price hw (by decide)
  obtain ⟨e,hh,ha,he⟩ := hl.find hw h.2.1
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0<e.card)
  have := Finset.card_erase_add_one hp
  obtain ⟨r,hr,s,hu,ht⟩ := Finset.one_lt_card.mp (by omega : 1<(e.erase p).card)
  obtain ⟨hr,hr'⟩ := Finset.mem_erase.mp hr
  obtain ⟨hu,hu'⟩ := Finset.mem_erase.mp hu
  have hn := Nat.le_mul_of_pos_left z (by have := h.1.pair.right.large;omega : 0<2*q)
  have ht' : SpanStar z p r s := ⟨hh.friend hp hr' hr.symm,hh.friend hp hu' hu.symm,ht⟩
  by_cases hy : p=3 ∧ r=5 ∨ p=5 ∧ r=3
  · exact SpanGrid.star_price (s:=r) (r:=s) ⟨ht'.2.1,ht'.1,ht.symm⟩
      h.2.1 hc hl h.1.before hn (he _ hp) (he _ hu') (by omega)
  exact SpanGrid.star_price ht' h.2.1 hc hl h.1.before hn (he _ hp) (he _ hr') hy

end A211384Rounding
#print axioms A211384Rounding.SpanGrid.star_price
#print axioms A211384Rounding.SpanFall.ceiling
