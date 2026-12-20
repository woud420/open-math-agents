import A211384Track22FiniteSlotSeven

/-!
# Keeping a large cost even when the last prime is unbounded
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.six_even_pair (h : Prior n) (hi : 1 < i) (hj : i ≤ j)
    (hu : 6*j≤u) (hn : u<n) :
    Q 2 j*Q 2 i*a (j/4)≤a u := by
  obtain ⟨c,hc,ho,h₁,h₂⟩ : ∃ c, 0<c ∧ ¬2∣c ∧ j/4≤c*i ∧ c*i ≤ j := by
    by_cases he : j/4 ≤ i
    · exact ⟨1,by decide,by decide,by omega,by omega⟩
    obtain ⟨c,hc,ho,h₁,h₂⟩ := interp_odd_near (by omega : 0 < i) (by omega : 0<j/4)
    exact ⟨c,hc,ho,h₁,by omega⟩
  have ht := h.interp_move (by decide : 0<2) hi hc (.inr ho) (by omega)
  have hv := h.interp_move (by decide : 0<2) (by omega : 1<j) (by decide : 0<3)
    (.inr (by decide)) (by omega)
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
    (Nat.mul_le_mul_left _ (term_mono h₁)) (Nat.le_trans ht (term_mono (by omega : 2*(c*i)≤3*j)))))
    (Nat.le_trans hv (term_mono (by omega : 2*(3*j)≤u)))

theorem six_even_root (hj : 32*t≤j) (hd : d=2*(t*j)) :
    Nat.sqrt d≤j/4 := by
  have h₁ := Nat.mul_le_mul_right j hj
  rw [Nat.mul_assoc] at h₁
  have h₂ := Nat.sqrt_le d
  have h₃ := Nat.mul_le_mul_left 16 h₂
  rw [show 16*(Nat.sqrt d*Nat.sqrt d)=(4*Nat.sqrt d)*(4*Nat.sqrt d) by
    rw [show 16=4*4 by decide];ac_rfl] at h₃
  have h₄ : 4*Nat.sqrt d≤j := Nat.le_of_not_lt fun hh=>Nat.not_lt_of_ge
    (Nat.le_trans h₃ (by omega)) (Nat.mul_lt_mul_of_lt_of_lt hh hh)
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.six_even_pair
#print axioms A211384Rounding.six_even_root
