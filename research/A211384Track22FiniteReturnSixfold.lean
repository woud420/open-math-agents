import A211384Track22FiniteReturnCeiling
import A211384Track22TriShift
import A211384Track22OffsetKRatio
import A211384Track22LevelAll

/-!
# An earlier tripling quotient below the sixfold quotient at any grouped drop
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.return_six (h : Prior (p*w*x)) (hx : 0<x)
    (hp : 24≤p) (hw : 30≤w) (hl : Q p (w*x)≤Q p x) :
    ∃ y, p*(w*x)≤6*y ∧ 3*y<p*(w*x) ∧ Q 3 y<Q 6 x := by
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by decide : 0<6) (by omega : 0<p)
  obtain ⟨j,hj,h₃,h₄⟩ := ceil_mul (by decide : 0<6) (by omega : 0<w)
  have hs : 3*(i*(j*(6*x)))<p*w*x := by
    have ha := Nat.mul_lt_mul_of_pos_right (show 2*(i*6)<3*p by omega)
      (Nat.mul_pos (by decide : 0<5) (Nat.mul_pos hj (by decide : 0<6)))
    have hb := Nat.mul_lt_mul_of_pos_left (show 5*(j*6)<6*w by omega)
      (Nat.mul_pos (by decide : 0<3) (by omega : 0<p))
    have hc := Nat.lt_trans ha hb
    rw [show 2*(i*6)*(5*(j*6))=20*(3*(i*(j*6))) by
      rw [show 20=2*5*2 by decide]
      conv_lhs => lhs; rhs; rhs; rw [show 6=2*3 by decide]
      ac_rfl,show 3*p*(6*w)=18*(p*w) by rw [show 18=3*6 by decide];ac_rfl] at hc
    rw [←Nat.mul_assoc j,←Nat.mul_assoc i,←Nat.mul_assoc 3]
    exact Nat.mul_lt_mul_of_pos_right (by omega : 3*(i*(j*6))<p*w) hx
  let y := i*(j*(6*x))
  have hs' : 3*y<p*w*x := hs
  have he : p*(w*x)≤6*y := by
    rw [show 6*y=i*6*(j*6)*x by unfold y;ac_rfl,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ h₃)
  refine ⟨y,he,by rw [←Nat.mul_assoc p];exact hs',?_⟩
  have hh := h.product hi hj (by omega : 1<6*x) (.inl ho) (by change y<_;omega)
  have hf := Nat.le_trans (Nat.mul_le_mul
    (term_mono (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right x h₁ : p*x≤ i*(6*x)))
    (term_mono (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right x h₃ : w*x≤j*(6*x)))) hh
  have hm := Nat.mul_le_mul_left (Q 3 y) hf
  change _≤Q 3 y*(a y*a (6*x)) at hm
  rw [←Nat.mul_assoc _ (a y),quot] at hm
  have hv := (weak_value (by omega : 0<w) hx).mp hl
  have hk := Nat.lt_of_le_of_lt hm (Nat.mul_lt_mul_of_pos_right
    (Nat.lt_of_lt_of_le (by have := gap hs'.le;omega) hv) (positive (by omega : 0<6*x)))
  rw [value,←quot p x,←quot 6 x] at hk
  rw [show Q p x*a (w*x)*(Q 6 x*a x)=Q 6 x*(Q p x*a x*a (w*x)) by ac_rfl] at hk
  exact Nat.lt_of_mul_lt_mul_right hk

end A211384Rounding
#print axioms A211384Rounding.Prior.return_six
