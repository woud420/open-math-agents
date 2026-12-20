import A211384Track22FiniteReturnNear

/-!
# The quotient at a large peak exceeds the quotient at every small divisor of the other side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.return_far (h : Prior (p*w*x)) (hy : 2280≤w*x)
    (hp : 38≤p) (hx : 0<x) (hl : x<70) : Q p x<Q p (w*x) := by
  apply Nat.lt_of_not_ge
  intro hh
  have hw : 30≤w := by
    apply Nat.le_of_not_lt
    intro he
    have := Nat.mul_le_mul (Nat.le_of_lt he) (Nat.le_of_lt hl)
    omega
  obtain ⟨y,h₁,h₂,h₃⟩ := h.return_six hx (by omega) hw hh
  have hv := Nat.le_trans (Nat.mul_le_mul hp hy) h₁
  rw [show 38*2280=86640 by decide] at hv
  rw [←Nat.mul_assoc p] at h₂
  have hc := h.return_control (by omega : 11≤y) h₂.le (by decide : 0<1389)
    (by rw [show 4*1389=5556 by decide];omega)
  exact Nat.not_lt_of_ge (Nat.le_trans (return_small hx hl).2.2.1
    (Nat.le_trans return_points.2.1 hc)) h₃

theorem Prior.return_any (h : Prior (p*w*x)) (hy : 2280≤w*x)
    (hp : 3≤p) (hx : 0<x) (hl : x<70) : Q p x≤Q p (w*x) := by
  by_cases hh : p≤37
  · exact h.return_near hy hp hh (by rw [Nat.mul_assoc]) hx hl
  exact (h.return_far hy (by omega) hx hl).le

theorem Peak.return_separate (h : Peak p q z) (hz : 1140≤z)
    (hx : 0<x) (hl : x<70) (hd : x∣q*z) : Q p x<Q p z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  by_cases he : p=2
  · subst p
    have hv := Nat.mul_lt_mul_of_pos_left (lt_index hq (by omega : 0<z)) (by decide : 0<2)
    rw [←Nat.mul_assoc] at hv
    exact Nat.lt_of_le_of_lt (return_small hx hl).1
      (Nat.lt_of_lt_of_le (by decide : 33<37) (h.before.pack_thirtySeven (by omega) hv))
  obtain ⟨w,hw⟩ := hd
  have hy : 2280≤w*x := by
    rw [Nat.mul_comm,←hw]
    exact Nat.mul_le_mul (by omega : 2≤q) hz
  have hn : Prior (p*w*x) := by
    rw [Nat.mul_assoc,Nat.mul_comm w x,←hw,←Nat.mul_assoc];exact h.before
  have hv := hn.return_any hy (by omega) hx hl
  rw [Nat.mul_comm w x,←hw] at hv
  exact Nat.lt_of_le_of_lt hv h.loss

end A211384Rounding
#print axioms A211384Rounding.Prior.return_far
#print axioms A211384Rounding.Prior.return_any
#print axioms A211384Rounding.Peak.return_separate
