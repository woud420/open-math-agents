import A211384Track22FiniteSpanProjectChain

/-!
# Combining a single ternary chain with the exceptional deletion
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {i j : Nat}

theorem SpanOddSet.chain_fee (hl : SpanOddSet 3 v l) (hv : 100≤v)
    (hc : SpanCeiling (3*v) 2) (hf : SpanFriend (3*v) p r) (hp : r<p)
    (ho : l.Pairwise (· > ·)) (hh : Prior n) (hn : 3*v≤n) :
    fee 3 l*a 2*3≤a (3*v-1)*a (v/2) := by
  have h₀ : ∀ i∈l, 1< i ∧ 3*i≤3*(v/2-1) := by
    intro i hi
    obtain ⟨t,ft,ht,ei,hi'⟩ := hl.entry (by decide) (by omega) hi
    have ht' := lane_small_prime ft.prime ht
    have := Nat.mul_le_mul_right i (by omega : 5≤t)
    exact ⟨hi',by omega⟩
  by_cases ha : ∀ i∈l, ∀ j∈l, j< i → 3*j≤ i
  · exact Nat.mul_le_mul (Nat.le_trans (span_project_ternary_chain h₀ ho (by omega) ha)
      (term_mono (by omega))) (Nat.le_trans (by decide : 3≤a 2) (term_mono (by omega)))
  push Not at ha
  obtain ⟨i,hi,j,hj,hh',hu⟩ := ha
  obtain ⟨w,he,hw,h₁⟩ := span_project_ternary_remove ho hj
  have h₂ : ∀ x∈w, ∀ y∈w, y<x → 3*y≤x := by
    intro x hx y hy hx'
    by_contra! hs
    exact (h₁ _ hy).2 (hl.ternary_same hv hc hf hp (h₁ _ hx).1 (h₁ _ hy).1 hx' hs hi hj hh' hu)
  have h₃ := span_project_ternary_chain (fun _ hx=>h₀ _ (h₁ _ hx).1) hw (by omega) h₂
  obtain ⟨t,u,ht,ej⟩ := hl.overlap hv hi hj hh' hu
  have f₃ : Factor (3*v) 3 := ⟨threePrime,v,rfl⟩
  have hu' : 11≤u := by
    by_cases ht' : t=5
    · have := ht.small hc f₃ ht'
      omega
    exact Nat.le_trans (by decide) (ht.large hc f₃ hf hp ht').2
  have h₄ := Nat.mul_le_mul_right j hu'
  have h₅ := Nat.mul_le_mul_left (Q 3 j)
    (Nat.le_trans (by decide : 3≤a 2) (term_mono (h₀ _ hj).1))
  rw [quot] at h₅
  have h₆ := Nat.le_trans h₅ (term_mono (by omega : 3*j≤2*(v/2-1)))
  rw [he]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul h₃ h₆)
      (Nat.le_trans (hh.product (by decide : 0<3) (by decide : 0<2)
        (by omega : 1<v/2-1) (.inl (by decide)) (by omega))
        (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))))

end A211384Rounding
#print axioms A211384Rounding.SpanOddSet.chain_fee
