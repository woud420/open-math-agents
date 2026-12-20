import A211384Track22FiniteSpanArchOuter

/-!
# Two more required layers for a tight cluster after rescaling
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b B i j : Nat} {e : Finset Nat}

theorem SpanFall.arch_limit (h : SpanFall q z) (hq : 24*B^2≤q)
    (hr : SpanOddDiv z r) (hs : SpanOddDiv z s) (hrs : 3*r<2*s) (hs' : s≤2*r)
    (he : ∀ d∈e, SpanOddDiv z d ∧ 3*(r*s)≤d ∧ d≤B)
    (hl : ∀ d∈e,∀ f∈e,5*d≤7*f) (hne : e.Nonempty)
    (hprice : Q 2 z*7^k≤a (z-1)^k) (hk : 0<k) :
    e.card+2≤k :=
  h.price_room hprice hk (h.arch_outer hq hr hs hrs hs' he hl hne).le

theorem SpanFall.arch_rescale (h : SpanFall q z) (hq : 24*B^2≤q)
    (hr : SpanOddDiv z r) (hs : SpanOddDiv z s) (hrs : 3*r<2*s) (hs' : s≤2*r)
    (he : ∀ d∈e, SpanOddDiv z (t*d) ∧ 3*(r*s)≤t*d ∧ t*d≤B)
    (hl : ∀ d∈e,∀ f∈e,5*d≤7*f) (hne : e.Nonempty)
    (hprice : Q 2 z*7^k≤a (z-1)^k) (hk : 0<k) :
    e.card+2≤k := by
  obtain ⟨d,hd⟩ := hne
  have ht : 0<t := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt (he d hd).1.1)
  have h₁ : ∀ u∈e.image (t*·),SpanOddDiv z u ∧ 3*(r*s)≤u ∧ u≤B := by
    intro u hu
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hu
    exact he _ hf
  have h₂ := h.arch_limit hq hr hs hrs hs' h₁ (by
    intro u hu v hv
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hv
    rw [Nat.mul_left_comm 5 t,Nat.mul_left_comm 7 t]
    exact Nat.mul_le_mul_left _ (hl f hf g hg)) ⟨_,Finset.mem_image.mpr ⟨d,hd,rfl⟩⟩ hprice hk
  rwa [Finset.card_image_of_injective _ (fun _ _ hh=>Nat.mul_left_cancel ht hh)] at h₂

end A211384Rounding
#print axioms A211384Rounding.SpanFall.arch_limit
#print axioms A211384Rounding.SpanFall.arch_rescale
