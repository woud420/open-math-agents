import A211384Track22FiniteOrbitMixedUpper

/-!
# A lower bound on the exceptional factor with no prime gap
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_mixed_cut (h : Peak p q (r*x))
    (hi : 0< i) (hp : 64*(i*i)≤p) (hq : 32*(i*i)≤q) (hw : 8*i≤r*x-1)
    (hr : 1<r) (hl : 3*r≤p) :
    a (r*x)^i*a (q*(r*x))≤a (r*x-1)^i*a (p*q*x) := by
  have h₀ := h.base
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have hp' := h.pair.left.large
  have hq' := h.pair.right.large
  have h₁ : 3*q*(r*x)≤p*q*x := by
    rw [Nat.mul_mul_mul_comm,Nat.mul_assoc p q]
    exact Nat.mul_le_mul_right _ hl
  have h₂ : p*q*x<p*q*(r*x) :=
    Nat.mul_lt_mul_of_pos_left (lt_index hr hx) (by positivity)
  generalize r*x=z at *
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
  exact h.orbit_mixed_upper hi hp hq hw h₁ h₂

theorem Peak.orbit_mixed_free (h : Peak p q (r*x))
    (hi : 0< i) (hp : 64*(i*i)≤p) (hq : 32*(i*i)≤q) (hw : 8*i≤r*x-1)
    (hr : 1<r) (hl : 3*r≤p) :
    a (r*x)^i≤a (r*x-1)^i*cofaceFree p (r*x) x := by
  have hz := h.base
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have h₀ := Nat.le_mul_of_pos_left i hi
  have h₁ := h.orbit_mixed_cut hi hp hq hw hr hl
  have h₂ := Nat.mul_le_mul_right (a (p*x)) (h.symm.joint_project hr (.inl (by omega)) hx)
  rw [quot,←Nat.mul_assoc q p,Nat.mul_comm q p] at h₂
  have h₃ := le_trans h₁ (Nat.mul_le_mul_left _ h₂)
  rw [←quot q (r*x),Nat.mul_left_comm,Nat.mul_left_comm (a (r*x-1)^i)] at h₃
  have h₄ := Nat.le_of_mul_le_mul_left h₃ (q_pos (by omega) (by omega))
  apply Nat.le_of_mul_le_mul_right _ (Nat.gcd_pos_of_pos_right (a (p*x))
    (positive (by omega : 0<r*x)))
  rw [Nat.mul_assoc (a (r*x-1)^i),cofaceFree,residual_mul]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (positive (by omega))
    (Nat.gcd_dvd_right ..))) h₄

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_mixed_cut
#print axioms A211384Rounding.Peak.orbit_mixed_free
