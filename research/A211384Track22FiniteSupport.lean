import A211384Track22FiniteGrowth

/-!
# Unconditional restrictions on small doubling quotients in ordered prefixes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem finite_odd_four (b c : Nat) :
    ∃ w, ∀ n y, Prior n → w≤y → 2*y<n → ¬2∣y → Q 2 y≤b → a y≤c*modulus y →
      ∃ p q r s, Factor y p ∧ Factor y q ∧ Factor y r ∧ Factor y s ∧
        7≤p ∧ p<q ∧ q<r ∧ r<s ∧ p*(q*(r*s))∣y := by
  rcases above_or_bounded with hg|⟨w,h⟩
  · exact hg.odd_four_distinct b c
  refine ⟨w,?_⟩
  intro n y hp hy hn
  have := h n hp
  omega

theorem finite_odd_list (b : Nat) :
    ∃ w, ∀ n x, Prior n → 1<x → 2*x<n → ¬2∣x → Q 2 x≤b →
      ∃ l : List Nat, (∀ p∈l, IsPrime p) ∧ l.prod=x ∧ l.length≤w := by
  rcases above_or_bounded with hg|⟨w,h⟩
  · obtain ⟨_,w,hw⟩ := hg.short_part b
    exact ⟨w+39,fun n x h hx hn ho hc =>
      (hw n x ⟨h,⟨hx,hn,hc⟩,ho⟩).bound (by omega)⟩
  refine ⟨w,?_⟩
  intro n x hp hx hn _ _
  obtain ⟨l,hl,he,ht⟩ := short_factorization (by omega : 0<x)
  exact ⟨l,hl,he,by have := h n hp;omega⟩

theorem finite_shared_peak (k t : Nat) :
    ∃ w, ∀ p q z, Peak p q z → p≤q → z≤k → w≤p*q*z →
      p=2 ∧ Shared (p*q*z) t (a (2*k)) := by
  rcases above_or_bounded with hg|⟨w,h⟩
  · exact hg.shared_peak k t
  refine ⟨w+1,?_⟩
  intro p q z hp _ _ hn
  have := h _ hp.before
  omega

end A211384Rounding
#print axioms A211384Rounding.finite_odd_four
#print axioms A211384Rounding.finite_odd_list
#print axioms A211384Rounding.finite_shared_peak
