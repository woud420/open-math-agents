import A211384Track22FiniteSpanProjectCut

/-!
# A shared pair and a chain of separated deletions
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z i j : Nat} {l : Finset Nat}

theorem SpanFriend.price (h : SpanFriend z p r) (hp : Prior n)
    (hz : 27≤z) (hn : z≤n) (hi : z=p*i) (hj : z=r*j)
    (hj' : 6≤j) (he : ¬(p=3 ∧ r=5 ∨ p=5 ∧ r=3)) (hu : j< i) :
    Q 2 i*(Q 2 j*7)≤a (z-1) := by
  have hp' := h.2.2.1
  have hr' := h.2.2.2.1
  have h₁ : Removed 2 z i := ⟨p,h.1.prime,by omega,hi⟩
  have h₂ : Removed 2 z j := ⟨r,h.2.1.prime,by omega,hj⟩
  have h₃ : i<2*j := Nat.lt_of_mul_lt_mul_left (a:=p) (by
    have hx := Nat.mul_lt_mul_of_pos_right h.2.2.2.2.2.1 (by omega : 0<j)
    rw [Nat.mul_assoc 2] at hx
    rw [Nat.mul_left_comm p 2,←hi, hj]
    exact hx)
  have h₄ : ¬(z=3*i ∧ z=5*j) := by
    rintro ⟨ha,hb⟩
    exact he (.inl ⟨Nat.mul_right_cancel (by omega : 0< i) (hi.symm.trans ha),
      Nat.mul_right_cancel (by omega : 0<j) (hj.symm.trans hb)⟩)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.le_trans (by decide : 7≤a 6) (term_mono hj')))) (hp.share_pair (by omega)
      h₁ h₂ hu h₃ hn h₄)

theorem span_sheet_friend (hz : 27≤z) (hi : Removed 2 z i)
    (hj : Removed 2 z j) (hl : i<j) (hu : j<2*i) :
    ∃ p r, SpanFriend z p r ∧ z=p*i ∧ z=r*j := by
  obtain ⟨p,hp,hp',ei⟩ := hi
  obtain ⟨r,hr,hr',ej⟩ := hj
  have h₁ := span_remove_lt (by omega) ej ei hl
  have h₂ := hr.large
  have h₃ : p<2*r := Nat.lt_of_mul_lt_mul_right (a:=i) (by
    rw [←ei,ej,Nat.mul_assoc,Nat.mul_left_comm 2]
    exact Nat.mul_lt_mul_of_pos_left hu (by omega))
  exact ⟨p,r,⟨⟨hp,i,ei⟩,⟨hr,j,ej⟩,by omega,by omega,by omega,by omega,h₃⟩,ei,ej⟩

theorem SpanStar.chain (h : SpanStar z p r s) (hz : 27≤z) (hc : SpanCeiling z 3)
    (hl : SpanSheet z l) (hi : z=p*i) (hj : z=r*j) :
    (∏ x∈(l.erase i).erase j, Q 2 x)*7≤a (z-1) := by
  have h₁ : ∀ x∈(l.erase i).erase j, x≠ i ∧ x≠j ∧ x∈l := by
    intro x hx
    obtain ⟨he,hf⟩ := Finset.mem_erase.mp hx
    exact ⟨(Finset.mem_erase.mp hf).1,he,(Finset.mem_erase.mp hf).2⟩
  have h₂ : ∀ x∈(l.erase i).erase j, ∀ y∈(l.erase i).erase j, x<y → 2*x≤y := by
    intro x hx y hy hh
    by_contra! hs
    obtain ⟨hx,hx',hx''⟩ := h₁ x hx
    obtain ⟨hy,hy',hy''⟩ := h₁ y hy
    obtain ⟨t,u,hf,ht,hu⟩ := span_sheet_friend hz ((hl.1 _).mp hx'') ((hl.1 _).mp hy'') hh hs
    have hp' := h.1.2.2.1
    have hr' := h.1.2.2.2.1
    exact h.edges hc hf
      (fun he=>hx (Nat.mul_left_cancel (by omega : 0<p) (by rw [←hi,←he,←ht])))
      (fun he=>hx' (Nat.mul_left_cancel (by omega : 0<r) (by rw [←hj,←he,←ht])))
      (fun he=>hy (Nat.mul_left_cancel (by omega : 0<p) (by rw [←hi,←he,←hu])))
      (fun he=>hy' (Nat.mul_left_cancel (by omega : 0<r) (by rw [←hj,←he,←hu])))
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 7≤a 6))
    (span_project_chain (fun _ hx=>hl.2 _ (h₁ _ hx).2.2) h₂ (by omega))

end A211384Rounding
#print axioms A211384Rounding.SpanFriend.price
#print axioms A211384Rounding.span_sheet_friend
#print axioms A211384Rounding.SpanStar.chain
