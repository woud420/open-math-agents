import A211384Track22Rectangle

/-!
# Reduction to the first failure with two bounded ratios
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


structure FirstRect (x y z w : Nat) : Prop where
  corner : ShortCorner x y z w
  tight : (w-1)*z<x*y
  before : RectBefore w
  fail : ¬Rect x y z w

theorem cut_rect (h : Corner x y z w) (hb : RectBefore w) (hf : ¬Rect x y z w) :
    ∃ i j d, ShortCorner i j d w ∧ ¬Rect i j d w := by
  suffices ∀ m x y z, 6*z+m=w → Corner x y z w → ¬Rect x y z w →
      ∃ i j d, ShortCorner i j d w ∧ ¬Rect i j d w by
    exact this (w-6*z) x y z (by have := h.height;omega) h hf
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro x y z hm h hf
    have go (i j d) (hd : z<d) (ha : Corner i j d w) (hh : ¬Rect i j d w) :=
      ih (w-6*d) (by have := ha.height;omega) i j d (by have := ha.height;omega) ha hh
    have order : ∃ u v, u≤v ∧ Corner u v z w ∧ ¬Rect u v z w := by
      rcases Nat.le_total x y with he|he
      · exact ⟨x,y,he,h,hf⟩
      exact ⟨y,x,he,⟨h.1,by have := h.2.2.1;omega,by have := h.2.2.1;omega,
        by rw [Nat.mul_comm y x];exact h.2.2.2⟩,fun hh => hf hh.symm⟩
    obtain ⟨x,y,he,h,hf⟩ := order
    have hz := h.1
    have hx := h.2.1
    have hy := h.2.2.1
    by_cases hl : 4*z≤x
    · obtain ⟨ha,hc,hu⟩ := h.double hl
      have hv := hb _ _ _ _ ha (by omega)
      have ht : ¬Rect x (2*y) (2*z) w := fun hh => hf (hv.compose hh (by omega) (by omega))
      exact go x (2*y) (2*z) (by omega) hc ht
    by_cases ho : 3*z≤x ∧ 4*z≤y
    · have hs : Corner y x z w := ⟨hz,by omega,by omega,by rw [Nat.mul_comm y x];exact h.2.2.2⟩
      obtain ⟨ha,hc,hu⟩ := hs.double ho.2
      have hv := hb _ _ _ _ ha (by omega)
      have ht : ¬Rect y (2*x) (2*z) w :=
        fun hh => hf (hv.compose hh (by omega) (by omega)).symm
      exact go y (2*x) (2*z) (by omega) hc ht
    by_cases hk : 9*z≤y
    · obtain ⟨ha,hc,hu⟩ := h.triple hk
      have hv := hb _ _ _ _ ha (by omega)
      have ht : ¬Rect (3*x) y (3*z) w :=
        fun hh => hf (hv.symm.compose hh.symm (by omega) (by omega)).symm
      exact go (3*x) y (3*z) (by omega) hc ht
    exact ⟨x,y,z,⟨h,by omega,by omega,by omega,by omega⟩,hf⟩

end A211384Rounding
#print axioms A211384Rounding.cut_rect
