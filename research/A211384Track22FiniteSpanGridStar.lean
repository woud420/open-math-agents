import A211384Track22FiniteSpanGridEdges

/-!
# Extracting a separated chain beside a small prime cluster
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B i j : Nat} {l e : Finset Nat}

def SpanActive (z p : Nat) (l : Finset Nat) := ∃ i∈l, z=p*i

theorem SpanGrid.find (h : SpanGrid z B m l) (hl : ¬SpanWidth l k) (_hz : 27≤z) :
    ∃ e, SpanPacket z e ∧ k<e.card ∧ ∀ p∈e,SpanActive z p l := by
  classical
  unfold SpanWidth at hl
  push Not at hl
  obtain ⟨i,hi,hs⟩ := hl
  let a := l.filter (fun j=>i≤j ∧ j<2*i)
  let f := fun j => z/j
  have hm : ∀ j∈a, Factor z (f j) ∧ 2<f j ∧ z=f j*j ∧ i≤j ∧ j<2*i := by
    intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    obtain ⟨p,hp,hp',he⟩ := h.removed hj
    have h₁ : f j=p := by unfold f;rw [he,Nat.mul_div_cancel _ (by have := (h.bound _ hj).1;have := h.floor;omega)]
    rw [h₁]
    exact ⟨⟨hp,j,he⟩,by have := hp.large;omega,he,hj'⟩
  have hf : Set.InjOn f a := by
    intro s hs t ht he
    obtain ⟨_,_,hs',_⟩ := hm s hs
    obtain ⟨_,ht',ht'',_⟩ := hm t ht
    exact Nat.mul_left_cancel (by omega : 0<f t) (by rw [←ht'',←he,←hs'])
  refine ⟨a.image f,⟨?_,?_⟩,by rw [Finset.card_image_of_injOn hf];exact hs,?_⟩
  rotate_right
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨j,(Finset.mem_filter.mp hj).1,(hm _ hj).2.2.1⟩
  · intro r hr
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(hm j hj).1,(hm j hj).2.1⟩
  intro r hr s hs
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨_,_,hu',hu'',_⟩ := hm u hu
  obtain ⟨_,hv',hv'',_,hv'''⟩ := hm v hv
  have ht := Nat.mul_lt_mul_of_pos_left (by omega : v<2*u) (by omega : 0<f v)
  apply Nat.lt_of_mul_lt_mul_right (a:=u)
  rw [←hu',Nat.mul_assoc]
  rw [Nat.mul_left_comm (f v) 2,← hv''] at ht
  exact ht

theorem SpanGrid.chain (h : SpanStar z p r s) (hz : 27≤z) (hc : SpanLocal z (B^2) 3)
    (hl : SpanGrid z B m l) (ha : i∈l) (hi : z=p*i) (hj : z=r*j) :
    (∏ x∈(l.erase i).erase j, Q 2 x)*a m≤a (z-1) := by
  have h₁ : ∀ x∈(l.erase i).erase j, x≠ i ∧ x≠j ∧ x∈l := by
    intro x hx
    obtain ⟨he,hf⟩ := Finset.mem_erase.mp hx
    exact ⟨(Finset.mem_erase.mp hf).1,he,(Finset.mem_erase.mp hf).2⟩
  have h₂ : ∀ x∈(l.erase i).erase j, ∀ y∈(l.erase i).erase j, x<y → 2*x≤y := by
    intro x hx y hy hh
    by_contra! hs
    obtain ⟨hx,hx',hx''⟩ := h₁ x hx
    obtain ⟨hy,hy',hy''⟩ := h₁ y hy
    obtain ⟨t,u,hf,ht,hu⟩ := span_sheet_friend hz (hl.removed hx'') (hl.removed hy'') hh hs
    have hp' := h.1.2.2.1
    have hr' := h.1.2.2.2.1
    exact SpanLocal.edges h hc hf (hl.limit ha hi) (hl.limit hx'' ht) (hl.limit hy'' hu)
      (fun he=>hx (Nat.mul_left_cancel (by omega : 0<p) (by rw [←hi,←he,←ht])))
      (fun he=>hx' (Nat.mul_left_cancel (by omega : 0<r) (by rw [←hj,←he,←ht])))
      (fun he=>hy (Nat.mul_left_cancel (by omega : 0<p) (by rw [←hi,←he,←hu])))
      (fun he=>hy' (Nat.mul_left_cancel (by omega : 0<r) (by rw [←hj,←he,←hu])))
  exact span_project_chain (fun _ hx=>hl.bound _ (h₁ _ hx).2.2) h₂ (by have := hl.low;omega)

end A211384Rounding
#print axioms A211384Rounding.SpanGrid.find
#print axioms A211384Rounding.SpanGrid.chain
