import A211384Track22OffsetLEvenJump
import A211384Track22FourBoundElevenResult
import A211384Track22FiniteSeven

/-!
# A smaller even or odd index and the four-prime restriction at eleven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem finite_even_or_odd (b c t : Nat) :
    ∃ w, ∀ n x, OffsetEven n b x → w≤x →
      a (2*x)≤b*modulus (2*x) →
      ∃ d, Removed 2 x d ∧ t≤d ∧
        (a (2*d)≤b*modulus (2*d) ∨ (Q 2 (2*d-1)≤b ∧ c*a (2*d-2)<a (2*d-1)
          ∧ a (2*d-1)=modulus (2*d-1))) := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.offset_even_or_odd b c t
  refine ⟨u+1,?_⟩
  intro n x h hx
  have := hu _ h.before
  have := h.below
  omega

theorem finite_four_eleven (b c : Nat) :
    ∃ w, ∀ n p q r s, Prior n → IsPrime p → IsPrime q → IsPrime r → IsPrime s →
      3≤p → 3≤q → 3≤r → 3≤s → w≤p*(q*(r*s)) → 2*(p*(q*(r*s)))<n →
      11∣p*(q*(r*s)) → Q 2 (p*(q*(r*s)))≤b → c*modulus (p*(q*(r*s)))<a (p*(q*(r*s))) := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.four_eleven b c
  refine ⟨u+1,?_⟩
  intro n p q r s h _ _ _ _ _ _ _ _ hx hn
  have := hu n h
  omega

end A211384Rounding
#print axioms A211384Rounding.finite_even_or_odd
#print axioms A211384Rounding.finite_four_eleven
