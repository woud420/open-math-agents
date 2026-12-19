import A211384Track22OffsetLTail

/-!
# An elementary small-base cap at the first decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem offset_small_values (hz : 1<z) (hu : z<24) : a (2*z+1)≤12*a z := by
  have hc : ∀ i : Fin 24, 1<i.val → a (2*i.val+1)≤12*a i.val := by decide
  exact hc ⟨z,hu⟩ hz

set_option maxRecDepth 10000 in
theorem offset_at_twentynine : Q 2 29=12 := by decide

theorem Prior.offset_small_bound (h : Prior (p*q*z)) (hz : 1<z) (hu : z<24)
    (hp : 564≤p) (hq : 10904≤q) : Q p z<Q p (q*z) := by
  apply Nat.lt_of_not_ge
  intro hl
  have hh := h.offset_upper hz (by decide : 1<2) (by decide : 1<29)
    (show 2*z+1=2*z+1 by rfl) (by omega) (by omega) hl
  rw [offset_at_twentynine] at hh
  exact Nat.not_le_of_lt hh (offset_small_values hz hu)

theorem Peak.offset_small_bound (h : Peak p q z) (hu : z<24) : p<564 ∨ q<10904 := by
  by_cases hp : p<564
  · exact .inl hp
  right
  exact Nat.lt_of_not_ge fun hq => Nat.not_le_of_lt
    (h.before.offset_small_bound h.base hu (by omega) hq) (Nat.le_of_lt h.loss)

end A211384Rounding
#print axioms A211384Rounding.offset_small_values
#print axioms A211384Rounding.offset_at_twentynine
#print axioms A211384Rounding.Prior.offset_small_bound
#print axioms A211384Rounding.Peak.offset_small_bound
