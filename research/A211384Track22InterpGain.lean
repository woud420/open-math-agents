import A211384Track22InterpTwo
import A211384Track22InterpOdd
import A211384Track22StepLossPrice

/-!
# A jump bounded by the doubling quotient at a smaller index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JumpBound (p z : Nat) := a z ≤ Q p z*a (z-1)

theorem Prior.interp_gain (h : Prior n) (hz : 26≤z) (hn : p*z<n)
    (hp : 9*((z+2)/3)≤p*z) :
    Q 2 ((z+2)/3)*a z ≤ Q p z*a (z-1) := by
  let d := (z+2)/3
  have ha := h.product (by decide : 0<3) (by decide : 0<3) (by unfold d;omega : 1<d)
    (.inl (by decide)) (by unfold d;omega)
  have hb := term_mono (by unfold d;omega : z≤3*d)
  have hc := Nat.le_trans (Nat.mul_le_mul hb hb) (Nat.le_trans ha
    (Nat.mul_le_mul_right _ (term_mono (by unfold d;omega : 3*(3*d)≤p*z))))
  rw [←quot p z,Nat.mul_right_comm (Q p z)] at hc
  have hd := Nat.le_of_mul_le_mul_right hc (positive (by omega : 0<z))
  exact Nat.le_trans (Nat.mul_le_mul_left (Q 2 d) hd)
    (by rw [Nat.mul_left_comm,quot];exact Nat.mul_le_mul_left _ (term_mono (by unfold d;omega)))

theorem Peak.interp_gain (h : Peak p q z) (hz : 26≤z) (hp : 4≤p ∨ p=3 ∧ 3∣z) :
    Q 2 ((z+2)/3)*a z ≤ Q p z*a (z-1) := by
  have hn := lt_index h.pair.right.large (Nat.mul_pos (by have := h.pair.left.large;omega : 0<p)
    (by omega : 0<z))
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at hn
  apply h.before.interp_gain hz hn
  rcases hp with hp|⟨rfl,hd⟩
  · have := Nat.mul_le_mul_right z hp
    omega
  omega

theorem Peak.jump_bound (h : Peak p q z) (hz : 26≤z) (hp : 4≤p ∨ p=3 ∧ 3∣z) :
    JumpBound p z :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (q_pos (by decide) (by omega))) (h.interp_gain hz hp)

theorem interp_cancel (hd : 0<d) (hy : 0<y) (he : a y=Q r x*a (s*x))
    (h₁ : Q r x ^ 2 * a d ≤ a (y-1))
    (h₂ : a (s*x)^2 ≤ a (2*y)*a d) :
    JumpBound 2 y := by
  have hi := Nat.mul_le_mul h₁ h₂
  rw [Nat.mul_right_comm,←Nat.mul_pow,←Nat.mul_assoc (a (y-1)),←he] at hi
  have hh := Nat.le_of_mul_le_mul_right hi (positive hd)
  rw [Nat.pow_two,←quot 2 y,Nat.mul_comm _ (Q 2 y*_),
    Nat.mul_right_comm (Q 2 y)] at hh
  exact Nat.le_of_mul_le_mul_right hh (positive hy)

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_gain
#print axioms A211384Rounding.Peak.interp_gain
#print axioms A211384Rounding.Peak.jump_bound
#print axioms A211384Rounding.interp_cancel
