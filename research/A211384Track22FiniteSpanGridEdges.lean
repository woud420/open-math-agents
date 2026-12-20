import A211384Track22FiniteSpanGridDouble

/-!
# Neighbor constraints on small prime factors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat}

theorem SpanLocal.third (h : SpanLocal z (B^2) 3) (hb : p≤B^2) (hp : SpanOddDiv z p)
    (h₁ : SpanNeighbor z p r) (h₂ : SpanNeighbor z p s)
    (h₃ : SpanNeighbor z p t) (hr : r≠s) (hs : r≠t) (ht : s≠t) : False := by
  obtain ⟨e,he,hd⟩ := span_project_triple h₁ h₂ h₃ hr hs ht
  have := h p hb hp e he
  omega

theorem SpanLocal.second (h : SpanLocal z (B^2) 2) (hb : p≤B^2) (hp : SpanOddDiv z p)
    (h₁ : SpanNeighbor z p r) (h₂ : SpanNeighbor z p s) (hr : r≠s) : False := by
  have hc : ({r,s}: Finset Nat).card=2 := by simp [hr]
  have := h p hb hp {r,s} (by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact h₁
    · exact h₂)
  omega

theorem SpanLocal.cut (h : SpanLocal z (B^2) 3) (h₁ : SpanFriend z p r)
    (h₂ : SpanFriend z p s) (he : r≠s) (h₃ : SpanFriend z t u)
    (hp : p≤B) (hb : t≤B) (ht : t≠p) (hr : t≠r) (hs : t≠s) (hu : u≠p) : False := by
  have ft := h₃.1
  have ht' := h₃.2.2.1
  exact h.third (by rw [Nat.pow_two];exact Nat.mul_le_mul hb hp) (span_packet_pair ft h₁.1 ht' h₁.2.2.1 ht)
    (h₁.lift ft ht' hr) (h₂.lift ft ht' hs) (h₃.lift_right h₁.1 h₁.2.2.1 hu.symm)
    (fun e=>he (Nat.mul_left_cancel (by omega : 0<t) e))
    (h₃.cross h₁.1 ht) (h₃.cross h₁.1 ht)

theorem SpanLocal.pair (h : SpanLocal z (B^2) 2) (h₁ : SpanFriend z p r)
    (h₂ : SpanFriend z t u) (hp : p≤B) (hb : t≤B) (ht : t≠p) (hr : t≠r) (hu : u≠p) : False := by
  have ft := h₂.1
  have ht' := h₂.2.2.1
  exact h.second (by rw [Nat.pow_two];exact Nat.mul_le_mul hb hp) (span_packet_pair ft h₁.1 ht' h₁.2.2.1 ht)
    (h₁.lift ft ht' hr) (h₂.lift_right h₁.1 h₁.2.2.1 hu.symm)
    (h₂.cross h₁.1 ht)


theorem SpanLocal.edges (h : SpanStar z p r s) (hc : SpanLocal z (B^2) 3)
    (h₁ : SpanFriend z t u) (hp : p≤B) (hb : t≤B) (hb' : u≤B)
    (ht : t≠p) (hr : t≠r) (hu : u≠p) (hv : u≠r) :
    False := by
  by_cases hs : t=s
  · apply hc.cut h.1 h.2.1 h.2.2 h₁.symm hp hb' hu hv _ ht
    exact hs ▸ h₁.2.2.2.2.1.symm
  exact hc.cut h.1 h.2.1 h.2.2 h₁ hp hb ht hr hs hu


theorem SpanLocal.unique (h : SpanLocal z (B^2) 2) (h₁ : SpanFriend z p r)
    (h₂ : SpanFriend z t u) (h₁' : p≤B) (h₂' : t≤B) : t=p ∧ u=r ∨ t=r ∧ u=p := by
  have h₀ : B≤B^2 := by rw [Nat.pow_two];exact Nat.le_mul_of_pos_left B (by have := h₁.2.2.1;omega)
  by_cases ht : t=p
  · left
    refine ⟨ht,?_⟩
    subst t
    exact Classical.byContradiction (h.second (by omega) h₁.start h₂.neighbor h₁.neighbor)
  by_cases hr : t=r
  · right
    refine ⟨hr,?_⟩
    subst t
    exact Classical.byContradiction (h.second (by omega) h₂.start h₂.neighbor h₁.symm.neighbor)
  by_cases hu : u=p
  · subst u
    exact False.elim (h.second (by omega) h₁.start h₂.symm.neighbor h₁.neighbor hr)
  exact False.elim (h.pair h₁ h₂ h₁' h₂' ht hr hu)

end A211384Rounding
#print axioms A211384Rounding.SpanLocal.third
#print axioms A211384Rounding.SpanLocal.second
#print axioms A211384Rounding.SpanLocal.cut
#print axioms A211384Rounding.SpanLocal.pair
#print axioms A211384Rounding.SpanLocal.edges
#print axioms A211384Rounding.SpanLocal.unique
