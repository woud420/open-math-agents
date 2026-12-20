import A211384Track22FiniteSpanGridSeparate

/-!
# Charging the small ternary factors after the grid bound
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l w' : List Nat} {i j B : Nat}

theorem span_grid_chain (hl : ∀ i∈l, m≤ i ∧ 3*i≤k)
    (ho : l.Pairwise (· > ·)) (hk : m≤k)
    (hs : ∀ i∈l, ∀ j∈l, j< i → 3*j≤ i) : fee 3 l*a m≤a k := by
  induction l generalizing k with
  | nil => rw [fee_nil,Nat.one_mul];exact term_mono hk
  | cons d l ih =>
    have h₀ := hl d (.head _)
    obtain ⟨ho,ho'⟩ := List.pairwise_cons.mp ho
    have h₁ := ih (fun j hj=>⟨(hl j (.tail _ hj)).1,hs d (.head _) j (.tail _ hj) (ho j hj)⟩)
      ho' h₀.1 (fun _ hi _ hj=>hs _ (.tail _ hi) _ (.tail _ hj))
    rw [fee_cons,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h₁) (by rw [quot];exact term_mono h₀.2)

theorem SpanSet.limit (h : SpanSet (3*v) (2*v) B l) (hv : 100≤v)
    (hi : i∈l) (he : 2*v=p*i) : p≤B := by
  obtain ⟨t,_,ht,hi'⟩ := h i hi
  exact (Nat.mul_right_cancel (Nat.pos_of_mul_pos_left (by omega : 0<p*i))
    (he.symm.trans hi')).symm ▸ ht

theorem SpanOddSet.grid_fee (hl : SpanOddSet 3 v w') (hv : 100≤v)
    (hc : SpanLocal (3*v) (B^2) 2) (hf : SpanFriend (3*v) p r) (hp : r<p) (hb : p≤B)
    (hs : l⊆w') (hl' : SpanSet (3*v) (2*v) B l)
    (hm : 2≤m) (hm' : m≤3*(v/2-1)) (hmi : ∀ i∈l,m≤ i)
    (ho : l.Pairwise (· > ·)) (hh : Prior n) (hn : 3*v≤n) :
    fee 3 l*a m*3≤a (3*v-1)*a (v/2) := by
  have h₀ : ∀ i∈l, m≤ i ∧ 3*i≤3*(v/2-1) := by
    intro i hi
    obtain ⟨t,ft,ht,ei,_⟩ := hl.entry (by decide) (by omega) (hs hi)
    have ht' := lane_small_prime ft.prime ht
    have := Nat.mul_le_mul_right i (by omega : 5≤t)
    exact ⟨hmi _ hi,by omega⟩
  by_cases ha : ∀ i∈l, ∀ j∈l, j< i → 3*j≤ i
  · exact Nat.mul_le_mul (Nat.le_trans (span_grid_chain h₀ ho (by omega) ha)
      (term_mono (by omega))) (Nat.le_trans (by decide : 3≤a 2) (term_mono (by omega)))
  push Not at ha
  obtain ⟨i,hi,j,hj,hh',hu⟩ := ha
  obtain ⟨w,he,hw,h₁⟩ := span_project_ternary_remove ho hj
  obtain ⟨t,u,ht,ej⟩ := hl.overlap hv (hs hi) (hs hj) hh' hu
  have f₃ : Factor (3*v) 3 := ⟨threePrime,v,rfl⟩
  have huB := hl'.limit hv hj ej
  have h₂ : ∀ x∈w, ∀ y∈w, y<x → 3*y≤x := by
    intro x hx y hy hx'
    by_contra! hhy
    obtain ⟨t',u',ht',ey⟩ := hl.overlap hv (hs (h₁ _ hx).1) (hs (h₁ _ hy).1) hx' hhy
    have hh₁ := ht.local_same ht' hc f₃ hf hp hb huB (hl'.limit hv (h₁ _ hy).1 ey)
    have hh₂ := ht.2.2.1
    have hh₃ := ht.2.2.2.1
    exact (h₁ _ hy).2 (Nat.mul_left_cancel (by omega : 0<u') (by rw [←ey,←hh₁,←ej]))
  have h₃ := span_grid_chain (fun _ hx=>h₀ _ (h₁ _ hx).1) hw (by omega) h₂
  have hu' : 11≤u := by
    by_cases ht' : t=5
    · have := ht.local_small hc f₃ ht' huB
      omega
    exact Nat.le_trans (by decide) (ht.local_large hc f₃ hf hp ht' hb huB).2
  have h₄ := Nat.mul_le_mul_right j hu'
  have h₅ := Nat.mul_le_mul_left (Q 3 j)
    (Nat.le_trans (by decide : 3≤a 2) (term_mono (Nat.le_trans hm (h₀ _ hj).1)))
  rw [quot] at h₅
  have h₆ := Nat.le_trans h₅ (term_mono (by omega : 3*j≤2*(v/2-1)))
  rw [he]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul h₃ h₆)
      (Nat.le_trans (hh.product (by decide : 0<3) (by decide : 0<2)
        (by omega : 1<v/2-1) (.inl (by decide)) (by omega))
        (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))))

end A211384Rounding
#print axioms A211384Rounding.span_grid_chain
#print axioms A211384Rounding.SpanSet.limit
#print axioms A211384Rounding.SpanOddSet.grid_fee
