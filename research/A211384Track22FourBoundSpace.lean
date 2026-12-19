import A211384Track22FourBoundCases

/-!
# Isolation for intersecting sevenfold intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.fb_space (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r s, Prior n → IsPrime q → IsPrime r → IsPrime s →
      7<q → q<r → r<s → w≤q*r → 2*(q*r)+3≤q*s → 2*(q*s)+3≤r*s →
      14*(r*s)<n → Q 2 (q*s)≤b → Q 2 (r*s)≤b → Q 2 (7*(q*r))≤b →
      Q 2 (7*(q*s))≤b → q*s<14*(q*r) → r*s<14*(q*s) → False := by
  obtain ⟨u,hu⟩ := hg.triples.isolated b
  refine ⟨u+100,?_⟩
  intro n q r s h _hq hr hs hh hi hj hw hxy hyz hn hf he hx hy h₁ h₂
  have gap (x y : Nat) (hx : u≤x) (hn : 14*y<n)
      (hy : 2*x≤y) (hl : y<14*x) (ha : Q 2 y≤b) (hb : Q 2 (7*x)≤b)
      (hg : 7*x+4≤y ∨ y+4≤7*x) : 2*y<7*x := by
    apply Nat.lt_of_not_ge
    intro hv
    rcases hg with h₃|h₃
    · exact hu n _ _ h (by omega) h₃ (by omega) (by omega) hb ha
    exact hu n _ _ h (by omega) h₃ (by omega) (by omega) ha hb
  have he₁ (x y z : Nat) (hx : 7<x) (hz : IsPrime z) (hl : 7<z) :
      7*(y*x)+4≤z*x ∨ z*x+4≤7*(y*x) := by
    have hi : z≠7*y := by
      intro hi
      rcases hz.factors 7 (by rw [hi];exact Nat.dvd_mul_right ..) with hk|hk <;> omega
    by_cases hs : 7*y<z
    · have := Nat.mul_le_mul_right x (by omega : 7*y+1≤z)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at this
      omega
    have := Nat.mul_le_mul_right x (by omega : z+1≤7*y)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at this
    omega
  have h₃ := he₁ q r s hh hs (by omega)
  rw [Nat.mul_comm r q,Nat.mul_comm s q] at h₃
  have h₄ := he₁ s q r (by omega) hr (by omega)
  have h₅ := gap (q*r) (q*s) (by omega) (by omega) (by omega) h₁ hf hx h₃
  have h₆ := gap (q*s) (r*s) (by omega) hn (by omega) h₂ he hy h₄
  have h₇ := he₁ r q s (by omega) hs (by omega)
  rw [Nat.mul_comm s r] at h₇
  rcases h₇ with h₈|h₈
  · exact hu n _ _ h (by omega) h₈ (by omega) (by omega) hx he
  exact hu n _ _ h (by omega) h₈ (by omega) (by omega) he hx

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fb_space
