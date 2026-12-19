import A211384Track22MixedRepeatFactors

/-!
# Transferring a doubling square through the sixfold center
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem OffsetEven.six_square (h : OffsetEven n b (3*d)) (hd : 1<d)
    (hn : 15*d<n) :
    Q 2 d*Q 2 d≤b*Q 3 (5*d) := by
  have h₁ := h.before.scale twoPrime hd (by decide : 0<5) (.inr (by decide)) (by omega)
  have h₂ := h.before.scale twoPrime hd (by decide : 0<7) (.inr (by decide)) (by omega)
  exact Nat.le_trans (Nat.mul_le_mul h₂ h₁) (tri_overlap (by omega : 0<5*d)
    (Nat.le_refl _) (by omega) (by omega) (by omega) h.low)

theorem OffsetEven.six_transfer (h : OffsetEven n b (3*d)) (he : OffsetEven n b y)
    (hd : 1<d) (hk : 0<k) (hu : y≤k*(5*d)) (hv : 3*(k*(5*d))≤4*y) :
    Q 2 d*Q 2 d≤b^2*Q 2 y := by
  have hn := he.below
  have hf := Nat.le_mul_of_pos_left (5*d) hk
  have ha := h.six_square hd (by omega)
  have hb := h.before.scale threePrime (by omega : 1<5*d) hk (.inl (by decide)) (by omega)
  have hc := Nat.mul_le_mul hb (term_mono hu)
  rw [quot] at hc
  have hl := Nat.mul_le_mul_right (a (2*y)) he.low
  rw [quot,show 2*(2*y)=4*y by omega,←quot 2 y,←Nat.mul_assoc] at hl
  have hh := Nat.le_of_mul_le_mul_right
    (Nat.le_trans hc (Nat.le_trans (term_mono hv) hl)) (positive he.pos)
  rw [Nat.pow_two,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hh)

theorem OffsetEven.six_wide (h : OffsetEven n b (3*d)) (he : OffsetEven n b y)
    (hd : 1<d) (hy : 15*d≤y) : Q 2 d*Q 2 d≤b^2*Q 2 y := by
  obtain ⟨k,hk,h₁,h₂⟩ := ceil_mul (by omega : 0<5*d) he.pos
  exact h.six_transfer he hd hk h₁ (by omega)

end A211384Rounding
#print axioms A211384Rounding.OffsetEven.six_square
#print axioms A211384Rounding.OffsetEven.six_transfer
#print axioms A211384Rounding.OffsetEven.six_wide
