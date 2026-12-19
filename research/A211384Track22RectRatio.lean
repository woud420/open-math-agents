import A211384Track22FirstRect

/-!
# All earlier quotients at separated scales beneath a first failed comparison
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem RectBefore.compare (h : RectBefore n) (hz : 1<z) (hp : 1<p)
    (hy : 3*z≤y ∨ (3≤p ∧ 2*z≤y)) (hn : p*y<n) : Q p z≤Q p y := by
  have hm : p*z*y≤p*y*z := by rw [Nat.mul_right_comm];exact Nat.le_refl _
  have hr : Rect (p*z) y z (p*y) := by
    rcases hy with hh|hh
    · exact h _ _ _ _ ⟨hz,Nat.mul_le_mul_right _ hp,hh,hm⟩ hn
    exact (h _ _ _ _ ⟨hz,hh.2,Nat.mul_le_mul_right _ hh.1,
      by rw [Nat.mul_comm y];exact hm⟩ hn).symm
  have hv : 0<y := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive (by omega : 0<z)) (positive hv))
  rw [←Nat.mul_assoc,quot,Nat.mul_comm (a z),←Nat.mul_assoc,quot]
  exact hr

theorem RectBefore.floor (h : RectBefore n) (hz : 1<z) (hy : 6*z≤y)
    (hn : 2*y<n) : Q 3 z≤Q 2 y^2 := by
  have hl := h.compare hz (by decide : 1<2) (.inl (by omega)) hn
  have hh := h.compare (by omega : 1<2*z) (by decide : 1<2) (.inl (by omega)) hn
  have hv := Nat.mul_le_mul hh hl
  rw [←q_mul (by decide : 0<2) (by omega),←Nat.pow_two (Q 2 y)] at hv
  apply Nat.le_trans _ hv
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [quot,quot]
  exact term_mono (by omega)

theorem TripleGrowth.rect_floor (hg : TripleGrowth) (b : Nat) :
    ∃ w, ∀ n y, RectBefore n → w≤y → 2*y<n → b<Q 2 y := by
  obtain ⟨u,hu⟩ := hg (b^2)
  refine ⟨6*(u+2),?_⟩
  intro n y h hy hn
  exact Nat.lt_of_not_ge fun he => Nat.not_le_of_lt (hu (u+2) (by omega))
    (Nat.le_trans (h.floor (by omega) hy hn) (Nat.pow_le_pow_left he _))

theorem RectBefore.earlier (h : RectBefore n) (hz : 1<z)
    (hu : 2*z≤x) (hv : 3*z≤y) (ha : x*y≤w*z) (hn : w<n)
    (hl : p*z≤x) : Q p z*a y≤a w := by
  have hh := h x y z w ⟨hz,hu,hv,ha⟩ hn
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [Nat.mul_right_comm,quot]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (term_mono hl)) hh

end A211384Rounding
#print axioms A211384Rounding.RectBefore.compare
#print axioms A211384Rounding.RectBefore.floor
#print axioms A211384Rounding.TripleGrowth.rect_floor
#print axioms A211384Rounding.RectBefore.earlier
