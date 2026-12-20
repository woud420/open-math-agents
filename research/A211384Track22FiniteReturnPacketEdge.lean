import A211384Track22FiniteReturnPacket

/-!
# The only unseparated binary and ternary pairs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_edge_binary (hr : IsPrime r) (hs : IsPrime s) (hp : 2<r) (hi : r<s)
    (hh : ¬ReturnEdge 2 r s) : r=3 ∧ s=5 := by
  have ha := odd_prime_not_even hr hp
  have hb := odd_prime_not_even hs (by omega)
  have h₁ : s<2*r := by
    by_contra! h
    exact hh (.inl ⟨1,by decide,.inr (by decide),by omega,by omega⟩)
  have h₂ : r≤6 := by
    by_contra! h
    exact hh (.inl ⟨3,by decide,.inr (by decide),by omega,by omega⟩)
  have h₃ : 3*r<2*s ∨ s≤6 := by
    by_contra! h
    exact hh (.inr ⟨3,by decide,.inr (by decide),by omega,by omega⟩)
  have h₄ : s≠9 := by
    intro he
    subst s
    have := hs.factors 3 (by decide)
    omega
  omega

theorem return_edge_odd (hp : IsPrime p) (ho : 3≤p) (hr : p<r) (hi : r<s)
    (hh : ¬ReturnEdge p r s) : r≤p^2 ∧ s<p*r := by
  constructor
  · by_contra! ht
    rw [Nat.pow_two] at ht
    exact hh (.inl ⟨p,by omega,.inl (odd_prime_not_even hp ho),Nat.mul_le_mul_left _ hi.le,ht⟩)
  by_contra! ht
  exact hh (.inl ⟨1,by decide,.inr (by decide),by omega,by omega⟩)

theorem return_edge_three (hr : IsPrime r) (hs : IsPrime s) (hp : 3<r) (hi : r<s)
    (hh : ¬ReturnEdge 3 r s) : r=5 ∧ (s=7 ∨ s=11 ∨ s=13) := by
  have ha := odd_prime_not_even hr hp.le
  have hb := odd_prime_not_even hs (by omega)
  have h₁ := return_edge_odd threePrime (by decide) hp hi hh
  rw [show 3^2=9 by decide] at h₁
  have h₂ : r≤6 ∨ 2*s<3*r := by
    by_contra! h
    exact hh (.inl ⟨2,by decide,.inl (by decide),by omega,by omega⟩)
  have h₃ : r≠9 := by
    intro he
    subst r
    have := hr.factors 3 (by decide)
    omega
  have h₄ : s≠9 := by
    intro he
    subst s
    have := hs.factors 3 (by decide)
    omega
  omega

end A211384Rounding
#print axioms A211384Rounding.return_edge_binary
#print axioms A211384Rounding.return_edge_odd
#print axioms A211384Rounding.return_edge_three
