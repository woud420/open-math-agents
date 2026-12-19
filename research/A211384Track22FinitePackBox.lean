import A211384Track22InterpPackPrefix
import A211384Track22OffsetLCeilDyadic

/-!
# An explicit upper bound for the odd prime of every surviving binary peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def packBox (r : Nat) := 4*recordBox (r*r)

def packCeiling (z : Nat) := (a (2*z)-1)/(2*a (z-1))

theorem Prior.pack_record (h : Prior n) (hn : q<n)
    (hc : ∀ d, 1<d → 2*d≤q → Q 2 d≤r) : q<packBox r := by
  apply Nat.lt_of_not_ge
  intro hi
  unfold packBox at hi
  obtain ⟨d,hd,he,hv⟩ := h.offset_double_record (by omega : recordBox (r*r)<n)
  exact Nat.not_le_of_lt hv (hc d hd (by omega))

theorem Peak.pack_ceiling (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hi : 1<d) (hl : 2*d≤q) : Q 2 d≤packCeiling z := by
  have ht := h.pack_prefix hz hb hs hf hi hl
  have hp := positive (by omega : 0<z-1)
  apply (Nat.le_div_iff_mul_le (by omega : 0<2*a (z-1))).mpr
  rw [Nat.mul_left_comm,←Nat.mul_assoc]
  omega

theorem Peak.pack_cap (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hh : packCeiling z≤r) : q<packBox r := by
  have hq := h.pair.right.large
  have := Nat.le_mul_of_pos_right (2*q) (by omega : 0<z)
  exact h.before.pack_record (by omega)
    (fun _ hi hl=>Nat.le_trans (h.pack_ceiling hz hb hs hf hi hl) hh)

theorem Peak.pack_box (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b) :
    q<packBox (packCeiling z) :=
  h.pack_cap hz hb hs hf (Nat.le_refl _)

end A211384Rounding
#print axioms A211384Rounding.Prior.pack_record
#print axioms A211384Rounding.Peak.pack_ceiling
#print axioms A211384Rounding.Peak.pack_cap
#print axioms A211384Rounding.Peak.pack_box
