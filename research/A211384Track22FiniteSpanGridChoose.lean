import A211384Track22FiniteSpanGridProducts

/-!
# Counting products in a multiplicative interval
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat} {e : Finset Nat}

theorem span_grid_choose (hs : ∀ p∈e, Factor z p ∧ 2<p)
    (ht : ∀ p∈e, t≤p ∧ p≤u*t) (hk : 0<k) :
    ∃ f : Finset Nat, f.card=e.card.choose k ∧
      ∀ r∈f, SpanOddDiv z r ∧ t^k≤r ∧ r≤u^k*t^k := by
  let S := e.powersetCard k
  have he : ∀ s∈S, ∀ p∈s, Factor z p :=
    fun _ h _ hp=>(hs _ ((Finset.mem_powersetCard.mp h).1 hp)).1
  have hu : Set.InjOn spanRoot S := by
    intro s h t h' hh
    exact span_root_unique (he _ h) (he _ h') hh
  refine ⟨S.image spanRoot,by rw [Finset.card_image_of_injOn hu];exact Finset.card_powersetCard ..,?_⟩
  intro r hr
  obtain ⟨s,hs',rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hs'',hc⟩ := Finset.mem_powersetCard.mp hs'
  refine ⟨⟨span_root_le (by omega) (fun _ hp=>(hs _ (hs'' hp)).2),
    span_root_odd (fun _ hp=>hs _ (hs'' hp)),span_root_dvd (he _ hs')⟩,?_,?_⟩
  · rw [←hc,←Finset.prod_const]
    exact Finset.prod_le_prod' (fun _ hp=>(ht _ (hs'' hp)).1)
  rw [←Nat.mul_pow,←hc]
  exact Finset.prod_le_pow_card s (fun p=>p) _ (fun _ hp=>(ht _ (hs'' hp)).2)

theorem SpanBunch.products (h : SpanBunch z t m (6^(m+1)))
    (ht : 2≤t) (hk : 0<k) (hm : k≤m) :
    ∃ d, t<d ∧ ∃ e : Finset Nat, e.card=m.choose k ∧
      ∀ r∈e, SpanOddDiv z r ∧ d^k≤r ∧ r≤2^(3*(m+1)*k)*d^k := by
  obtain ⟨l,ho,hl,hp,hh⟩ := h
  have he : l.toFinset.card=m := (List.toFinset_card_of_nodup ho.nodup).trans hl
  have h₀ : l.toFinset.Nonempty := Finset.card_pos.mp (by omega)
  let d := l.toFinset.min' h₀
  have hd : d∈l := List.mem_toFinset.mp (l.toFinset.min'_mem _)
  have h₁ : ∀ p∈l.toFinset, Factor z p ∧ 2<p := by
    intro p h
    obtain ⟨fp,ht'⟩ := hp p (List.mem_toFinset.mp h)
    exact ⟨fp,by omega⟩
  have h₂ : ∀ p∈l.toFinset,d≤p ∧ p≤2^(3*(m+1))*d := by
    intro p h
    refine ⟨Finset.min'_le _ _ h,Nat.le_trans (hh p (List.mem_toFinset.mp h) _ hd) ?_⟩
    rw [Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 6≤2^3) _)
  obtain ⟨e,hc,hf⟩ := span_grid_choose h₁ h₂ hk
  rw [he] at hc
  rw [←Nat.pow_mul] at hf
  exact ⟨d,(hp _ hd).2,e,hc,hf⟩

end A211384Rounding
#print axioms A211384Rounding.span_grid_choose
#print axioms A211384Rounding.SpanBunch.products
