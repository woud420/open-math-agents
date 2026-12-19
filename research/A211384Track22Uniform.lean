import A211384Track22Back

/-!
# Uniform growth at all prime scales under strict earlier comparisons
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def binary : Nat → Nat
  | 0 => 4
  | b+1 => 3*binary b+3+2*threshold (price (binary b) b)

theorem binary_large (b : Nat) : 4≤binary b := by
  induction b with
  | zero => exact Nat.le_refl _
  | succ b ih =>
    rw [binary]
    omega

theorem StrictBefore.binary_bound (h : StrictBefore n) (b : Nat) :
    Lower n 2 (binary b) b := by
  induction b with
  | zero => exact fun _ _ _ => Nat.zero_le _
  | succ b ih =>
    intro x hx hl
    rw [binary] at hx
    apply Nat.lt_of_not_ge
    intro hc
    apply h.low_three (binary_large b) ih (by omega) hl hc
    intro y hy hv
    exact h.three (by omega) (by omega)

def uniform (b : Nat) := binary b+threshold b

theorem StrictBefore.uniform_bound (h : StrictBefore n) (hp : IsPrime p) (b : Nat) :
    Lower n p (uniform b) b := by
  intro x hx hl
  unfold uniform at hx
  by_cases he : p=2
  · subst p
    exact h.binary_bound b x (by omega) hl
  exact h.odd hp he b x (by omega) hl

theorem FirstWeak.side_floor (h : FirstWeak p q z) (hz : uniform b≤z) :
    b≤Q p z ∧ b≤Q q z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hi := h.base
  have hl := lt_index hq (Nat.mul_pos (by omega : 0<p) (by omega : 0<z))
  have hr := lt_index hp (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  rw [Nat.mul_left_comm] at hl
  exact ⟨h.before.uniform_bound h.pair.left b z hz (by rwa [Nat.mul_assoc]),
    h.before.uniform_bound h.pair.right b z hz (by rwa [Nat.mul_assoc])⟩

end A211384Rounding
#print axioms A211384Rounding.StrictBefore.binary_bound
#print axioms A211384Rounding.StrictBefore.uniform_bound
#print axioms A211384Rounding.FirstWeak.side_floor
