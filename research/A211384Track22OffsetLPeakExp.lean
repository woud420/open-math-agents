import A211384Track22OffsetLPolyOrder
import A211384Track22OffsetLExponent

/-!
# Explicit lower bounds at a first decrease, with all earlier equalities allowed
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.offset_lower (h : Peak p q z) (hz : 24≤z)
    (hm : 6*z≤v) (hb : 10000000000≤v)
    (hp : 4*v^600000≤p) (hq : 4*v^600000*(576*(z*z)^5)≤q)
    (hi : 0< i) (ho : ¬2∣i) (hs : k*i+2≤z) (hk : k=2 ∨ k=3)
    (ha : r*a (z-1)≤a z) : r^((k-1)*i)<Q k z := by
  obtain ⟨hu,hw⟩ := h.offset_rigid hz hm hb hp hq
  exact hu.spread_lower h.before (by omega) hi ho hs hk (Nat.le_refl _) hw ha

theorem Peak.offset_double_exp (h : Peak p q z) (hz : 24≤z)
    (hm : 6*z≤v) (hb : 10000000000≤v)
    (hp : 4*v^600000≤p) (hq : 4*v^600000*(576*(z*z)^5)≤q)
    (ha : r*a (z-1)≤a z) : r^((z-5)/2) < Q 2 z := by
  let i := 2*((z-4)/4)+1
  have hh : (z-5)/2≤ i ∧ 0< i ∧ ¬2∣i ∧ 2*i+2≤z := by unfold i;omega
  by_cases hr : 0<r
  · have hx := h.offset_lower hz hm hb hp hq hh.2.1 hh.2.2.1 hh.2.2.2 (.inl rfl) ha
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right hr (by omega)) hx
  rw [show r=0 by omega, Nat.zero_pow (by omega)]
  exact q_pos (by decide) (by omega)

theorem Peak.offset_triple_exp (h : Peak p q z) (hz : 24≤z)
    (hm : 6*z≤v) (hb : 10000000000≤v)
    (hp : 4*v^600000≤p) (hq : 4*v^600000*(576*(z*z)^5)≤q)
    (ha : r*a (z-1)≤a z) : r^(2*((z-7)/3)) < Q 3 z := by
  let i := 2*((z-5)/6)+1
  have hh : (z-7)/3≤ i ∧ 0< i ∧ ¬2∣i ∧ 3*i+2≤z := by unfold i;omega
  by_cases hr : 0<r
  · have hx := h.offset_lower hz hm hb hp hq hh.2.1 hh.2.2.1 hh.2.2.2 (.inr rfl) ha
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right hr (by omega)) hx
  rw [show r=0 by omega, Nat.zero_pow (by omega)]
  exact q_pos (by decide) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.offset_lower
#print axioms A211384Rounding.Peak.offset_double_exp
#print axioms A211384Rounding.Peak.offset_triple_exp
