import A211384Track22FiniteOrbitWidth
import A211384Track22OrbitRecord

/-!
# A large modulus in the window forced by consecutive growth
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_interval_jump (h : Peak p q (w+1)) (hp : 60≤p) (hq : 60≤q)
    (hw : 26≤w) (h₀ : 4*k+16≤ i) (hd : Q p (w+1)*a w<6*Q p w)
    (hc : 0<c) (he : 2*(c+i)≤p) (hu : c+i≤2*c)
    (hy : 4*((c+i)*(c+i))≤q) :
    ∃ d, w<d ∧ d≤3*w ∧ a w^(2*k+6)<modulus d ∧ a d≤d*modulus d := by
  apply orbit_record_fee (by omega) (by omega) (Nat.le_self_pow (by omega) _)
  by_contra! h₁
  have h₂ := above (by omega : 1<w)
  have h₃ := Nat.le_self_pow (by omega : 2*k+6≠0) (a w)
  have h₄ := Nat.mul_le_mul_right (a w^(2*k+6)) (by omega : 3*w-w+1≤3*a w)
  rw [Nat.succ_mul] at h₄
  have h₅ : a (3*w)≤a w^(2*k+8) := by
    rw [show 2*k+8=2+(2*k+6) by omega,Nat.pow_add,Nat.pow_two]
    exact le_trans (by omega : a (3*w)≤3*a w*a w^(2*k+6))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  have ha := step_base_size (by omega : 26≤w+1)
  rw [Nat.add_sub_cancel] at ha
  have hc' := Nat.mul_pos hc (show 0<w by omega)
  have hu' : c*w≤q*(w+1) := by
    have := Nat.le_mul_of_pos_right (c+i) (by omega : 0<c+i)
    exact Nat.mul_le_mul (by omega) (by omega)
  have hl : 20*(c*w)≤p*q*(w+1) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) hu'
  have hf := h.slow_cap hp hq (by omega) (by omega) hd
    (by have := Nat.le_mul_of_pos_left w hc;omega : 1<c*w) hl
  have hh := h.before.walk_power (by omega : 1<w) h.pair.left he hc
    (Nat.mul_le_mul hy (show w≤w+1 by omega)) (by rw [Nat.mul_assoc])
    (lt_trans (Nat.mul_lt_mul_of_pos_right h.loss (by omega)) hd)
  have ht : a ((c+i)*w)≤Q 2 (c*w)*a (c*w) := by
    rw [quot,←Nat.mul_assoc]
    exact term_mono (Nat.mul_le_mul_right _ hu)
  apply Nat.not_lt_of_ge h₀
  exact slow_count (by omega : 36≤a w) (positive hc')
    (lt_of_lt_of_le hf (Nat.mul_le_mul_left _ (h₅)))
    (le_trans hh (Nat.mul_le_mul_left _ ht))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_interval_jump
