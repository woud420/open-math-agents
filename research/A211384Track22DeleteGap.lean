import A211384Track22Deletion

/-!
# A transfer inequality between every two prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Removed.separation (h : Removed 3 x d) (h' : Removed 3 x y) (hx : 0<x) (ho : ¬2∣x) (hl : d<y) :
    (IsPrime d ∧ IsPrime y) ∨ 3*d+4≤y ∨ y+4≤3*d := by
  obtain ⟨r,s,t,hpr,hs,_,_,ht,h₁,h₂,_⟩ := h.common h' hx hl
  by_cases he : t=1
  · subst t
    simp only [Nat.mul_one] at h₁ h₂
    subst d y
    exact .inl ⟨by assumption,hs⟩
  have hw : ¬2∣d := fun hv => ho (Nat.dvd_trans hv h.dvd)
  have hu : ¬2∣y := fun hv => ho (Nat.dvd_trans hv h'.dvd)
  have hr : ¬2∣r := fun hv => hw (Nat.dvd_trans hv ⟨t,h₁⟩)
  have hv : ¬2∣s := fun hv => hu (Nat.dvd_trans hv ⟨t,h₂⟩)
  have hn : s≠3*r := by
    intro hh
    have := (hs.factors r (by rw [hh];exact Nat.dvd_mul_left ..)).resolve_left
      (by have := hpr.large; omega)
    omega
  right
  rw [h₁,h₂,←Nat.mul_assoc]
  by_cases ht' : s<3*r
  · have := Nat.mul_le_mul_right t (by omega : s+2≤3*r)
    rw [Nat.add_mul] at this
    omega
  have := Nat.mul_le_mul_right t (by omega : 3*r+2≤s)
  rw [Nat.add_mul] at this
  omega

theorem AboveTwo.deleted_square (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x d y, LowThree n b x → Removed 3 x d → Removed 3 x y → w≤d → d<y →
      Q 3 d*Q 3 d≤b^5*Q 3 y := by
  obtain ⟨u,hu⟩ := hg.near_tripling b
  obtain ⟨v,hv⟩ := hg.triples.isolated b
  refine ⟨u+v+5,?_⟩
  intro n x d y h hd hy hw hl
  have h₁ := h.part hd.dvd
  have h₂ := h.part hy.dvd
  have h₃ := h₁.base_low (by omega)
  have h₄ := h₂.base_low (by omega)
  have hn := h₂.below
  have ht : 2*d<y := Nat.lt_of_not_ge fun he =>
    hv n (3*d) (3*y) h.prior (by omega) (by have := h₁.odd;have := h₂.odd;omega)
      (by omega) hn h₁.low h₂.low
  rcases hd.separation hy h.pos h.odd hl with ⟨h₅,h₆⟩|h₅|h₅
  · exact hu n d y h.prior (by omega) h₅ h₆ hl hn h₃ h₄ h₁.low h₂.low
  · have hh : 6*d<y := Nat.lt_of_not_ge fun he =>
      hv n (3*d) y h.prior (by omega) h₅ (by omega) (by omega) h₁.low h₄
    exact h.wide hd.dvd hy.dvd (by omega) (.inl (by omega))
  exact False.elim (hv n y (3*d) h.prior (by omega) h₅ (by omega) (by omega) h₄ h₁.low)

end A211384Rounding
#print axioms A211384Rounding.Removed.separation
#print axioms A211384Rounding.AboveTwo.deleted_square
