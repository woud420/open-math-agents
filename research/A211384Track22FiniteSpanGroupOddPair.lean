import A211384Track22FiniteSpanGroupOddGap

/-!
# Fitting the first two odd deletions in one multiplicative rectangle
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_odd_pair (h : Prior n) {i j : Nat} (hp : p=3 ∨ p=5 ∨ p=7)
    (hv : 100≤v) (hn : p*v≤n) (hr : IsPrime r) (hs : IsPrime s)
    (h₁ : p<r) (h₂ : r<s) (hi : 2*v=r*i) (hj : 2*v=s*j) :
    a (p*i)*a (p*j)≤a (p*v-1)*a (v/2) := by
  have hr' := lane_small_prime hr (by omega)
  have hs' := lane_small_prime hs (by omega)
  have ht : ∃ k, 0<k ∧ p*i≤3*(v/2-1) ∧ p*j≤k*(v/2-1) ∧ 3*(k*(v/2-1))≤p*v-1 := by
    rcases hp with rfl|rfl|rfl
    · have := Nat.mul_le_mul_right i (by omega : 5≤r)
      have := Nat.mul_le_mul_right j (by omega : 7≤s)
      exact ⟨2,by omega⟩
    · have := Nat.mul_le_mul_right i (by omega : 7≤r)
      have := Nat.mul_le_mul_right j (by omega : 11≤s)
      exact ⟨2,by omega⟩
    have := Nat.mul_le_mul_right i (by omega : 11≤r)
    have := Nat.mul_le_mul_right j (by omega : 13≤s)
    exact ⟨3,by omega⟩
  obtain ⟨k,hk,h₃,h₄,h₅⟩ := ht
  have := Nat.mul_le_mul_right v (by omega : 3≤p)
  exact Nat.le_trans (Nat.mul_le_mul (term_mono h₃) (term_mono h₄)) (Nat.le_trans
    (h.product (by decide : 0<3) hk (by omega : 1<v/2-1) (.inl (by decide)) (by omega))
    (Nat.mul_le_mul (term_mono h₅) (term_mono (by omega))))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_odd_pair
