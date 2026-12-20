import A211384Track22FiniteSpanGroupOddFront

/-!
# Two binary resets at a multiple of three, five or seven force a cluster of four
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_odd_high (h : Prior n) (hp : IsPrime p) (hh : p=3 ∨ p=5 ∨ p=7)
    (hv : 100≤v) (hn : p*v≤n) (he : SpanAbove (p*v) p)
    (ha : a (p*v)=modulus (p*v)) (hb : a (2*(p*v))=modulus (2*(p*v)))
    (ht : ¬SpanFourDense (p^3) (p*v)) :
    8*a (2*(p*v))≤a (p*v-1)^3 := by
  have h₀ := Nat.mul_le_mul_right v (by omega : 3≤p)
  obtain ⟨l,ho,hl⟩ := span_odd_set (by omega : 2<p) (by omega : 0<v) he
  obtain ⟨ho',hs⟩ := hl.extend hp (by omega) (by omega) ho ht
  have h₁ := h.span_break_front hp (.inr ⟨by omega, Nat.le_refl _⟩) hs ho' (by omega)
    (by omega) (by
      intro i hi
      obtain ⟨_,_,_,_,hi⟩ := hl.entry (by omega) (by omega) hi
      exact hi) (by
        intro front hm hw hy u _ hu hi
        exact (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr
          (h.span_odd_front hh hv hn hl hm hw hy hu hi))
  have h₂ := (Nat.le_div_iff_mul_le (by decide : 0<3)).mp h₁
  have h₃ := q_pos (by omega : 0<p) (by omega : 0<v/2)
  have h₄ := Nat.le_of_dvd (Nat.mul_pos h₃ (Nat.mul_pos (positive (by omega : 0<2*v))
    (fee_pos (by omega) (by omega : 0<2*v) (by
      intro i hi
      obtain ⟨r,hr,hh,he⟩ := (hl i).mp hi
      exact ⟨r,hr,by omega,he⟩)))) (hl.consecutive hp (by omega) (by omega) he ha hb)
  have h₅ := Nat.mul_lt_mul_of_pos_left (by omega : v/2<v) (by omega : 0<p)
  have h₆ := Nat.mul_le_mul (term_mono (by omega : 2*v≤p*v-1))
    (Nat.mul_le_mul (term_mono (by omega : p*(v/2)≤p*v-1)) h₂)
  rw [←quot p (v/2)] at h₆
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<v/2))
  rw [Nat.pow_succ',Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide : 8≤a 2*3) h₄))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₆ (Nat.le_of_eq (by ac_rfl))))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_odd_high
