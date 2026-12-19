import A211384Track22OffsetLCeilDyadic

/-!
# Every ordered peak beyond the explicit box has first prime two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- An absolute computable bound for the larger prime at fixed z. -/
def oddBox (z : Nat) := 8*recordBox (Q 31 z*Q 31 z)

theorem Prior.offset_ordered_box (h : Prior (p*q*z)) (hp : 3≤p) (hl : p≤q)
    (hz : 1<z) (hh : Q p (q*z)≤Q p z) : q*z<oddBox z := by
  apply Nat.lt_of_not_ge
  intro hx
  have he (u : Nat) (hu : u≤31) : Q u z≤Q 31 z := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
    rw [quot,quot]
    exact term_mono (Nat.mul_le_mul_right _ hu)
  by_cases hw : 32≤p
  · obtain ⟨t,ht,hn,hc⟩ := h.compress hw (by omega) hz hh
    have ht' : oddBox z≤t := Nat.le_trans hx ht
    exact Nat.not_le_of_lt (h.offset_double_ridge (by decide : 3≤3) ht' hn.le)
      (Nat.le_trans hc (he 16 (by decide)))
  exact Nat.not_le_of_lt (h.offset_double_ridge hp hx (by rw [Nat.mul_assoc]))
    (Nat.le_trans hh (he p (by omega)))

theorem Peak.offset_ordered_box (h : Peak p q z) (hp : 3≤p) (hl : p≤q) :
    q*z<oddBox z := h.before.offset_ordered_box hp hl h.base (Nat.le_of_lt h.loss)

theorem Peak.offset_fixed_box (h : Peak p q z) (hp : 3≤p) (hl : p≤q) :
    p*q*z < oddBox z*oddBox z := by
  have hh := h.offset_ordered_box hp hl
  have := Nat.le_mul_of_pos_right q (by have := h.base;omega : 0<z)
  rw [Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : p≤oddBox z))
    (Nat.mul_lt_mul_of_pos_left hh (by omega))

theorem Peak.offset_binary (h : Peak p q z) (hl : p≤q) (hh : oddBox z≤q*z) :
    p=2 := by
  have := h.pair.left.large
  exact Nat.le_antisymm (Nat.le_of_not_lt fun hp =>
    Nat.not_le_of_lt (h.offset_ordered_box hp hl) hh) this

end A211384Rounding
#print axioms A211384Rounding.Prior.offset_ordered_box
#print axioms A211384Rounding.Peak.offset_ordered_box
#print axioms A211384Rounding.Peak.offset_fixed_box
#print axioms A211384Rounding.Peak.offset_binary
