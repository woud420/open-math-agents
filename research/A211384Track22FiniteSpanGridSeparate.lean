import A211384Track22FiniteSpanGridThird

/-!
# Uniqueness of a ternary overlap below the cutoff
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat}

theorem SpanTernary.local_small (h : SpanTernary z t u) (hc : SpanLocal z (B^2) 2)
    (f₃ : Factor z 3) (ht : t=5) (hb : u≤B) : u=11 ∨ u=13 := by
  obtain ⟨ft,fu,_,hu,h₁⟩ := h
  have h₂ : SpanFriend z t 3 := ⟨ft,f₃,by omega,by decide,by omega,by omega,by omega⟩
  have h₀ : B≤B^2 := by rw [Nat.pow_two];exact Nat.le_mul_of_pos_left B (by omega)
  have h₃ : 2*t≤u := by
    by_contra! h₄
    have h₅ : SpanFriend z t u := ⟨ft,fu,by omega,by omega,by omega,h₄,by omega⟩
    exact hc.second (by omega) h₂.start h₂.neighbor h₅.neighbor (by omega)
  have := lane_small_prime fu.prime (by omega)
  omega

theorem SpanTernary.local_large (h : SpanTernary z t u) (hc : SpanLocal z (B^2) 2)
    (f₃ : Factor z 3) (hf : SpanFriend z p r) (hp : r<p) (ht : t≠5) (ha : p≤B) (hb : u≤B) :
    SpanFriend z t u ∧ 13≤u := by
  obtain ⟨ft,fu,ht',hu,h₁⟩ := h
  have h₂ := lane_small_prime ft.prime ht'
  have h₃ := lane_small_prime fu.prime (by omega)
  have h₀ : B≤B^2 := by rw [Nat.pow_two];exact Nat.le_mul_of_pos_left B (by omega)
  have h₄ : SpanFriend z t u :=
    ⟨ft,fu,by omega,by omega,by omega,hc.ternary hf hp f₃ ft fu (by omega) hu h₁ ha hb,by omega⟩
  refine ⟨h₄,?_⟩
  by_contra! hu'
  have h₅ : SpanNeighbor z u (3*t) :=
    ⟨span_packet_pair f₃ ft (by decide) (by omega) (by omega),
      (span_project_neq fu (by omega) (by omega : 1<t)).symm,by omega,by omega⟩
  exact hc.second (by omega) h₄.symm.start h₄.symm.neighbor h₅ (by omega)

theorem SpanTernary.local_same (h : SpanTernary z t u) (h' : SpanTernary z x y)
    (hc : SpanLocal z (B^2) 2) (f₃ : Factor z 3) (hf : SpanFriend z p r) (hp : r<p) (ha : p≤B) (hb : u≤B) (hy : y≤B) :
    u=y := by
  have h₁ := h.2.2.1
  have h₂ := h'.2.2.1
  have h₃ := h.2.2.2.1
  have h₄ := h'.2.2.2.1
  by_cases ht : t=5
  · have h₅ : SpanFriend z t 3 := ⟨h.1,f₃,by omega,by decide,by omega,by omega,by omega⟩
    by_cases hx : x=5
    · have := h.local_small hc f₃ ht hb
      have := h'.local_small hc f₃ hx hy
      by_contra he
      have h₆ : SpanFriend z u y := ⟨h.2.1,h'.2.1,by omega,by omega,he,by omega,by omega⟩
      have := hc.unique h₅ h₆ (by omega) (by omega)
      omega
    have := hc.unique h₅ (h'.local_large hc f₃ hf hp hx ha hy).1 (by omega) (by omega)
    omega
  have h₅ := (h.local_large hc f₃ hf hp ht ha hb).1
  by_cases hx : x=5
  · have h₆ : SpanFriend z x 3 := ⟨h'.1,f₃,by omega,by decide,by omega,by omega,by omega⟩
    have := hc.unique h₅ h₆ (by omega) (by omega)
    omega
  have := hc.unique h₅ (h'.local_large hc f₃ hf hp hx ha hy).1 (by omega) (by omega)
  omega

end A211384Rounding
#print axioms A211384Rounding.SpanTernary.local_small
#print axioms A211384Rounding.SpanTernary.local_large
#print axioms A211384Rounding.SpanTernary.local_same
