import A211384Track22RecoverShoreBase

/-!
# An extended recovery interval with a superlinear growth factor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter

def Shore (z q : ℕ) : Prop :=
  4*z^2 < (3*q+1)*(3*(q/12))

theorem SlowLoss.shore_width (h : SlowLoss n z q) :
    4*(q/12) ≤ z ∧ z ≤ 9*(q/12) ∧ 9*(q/12) < 2*z ∧ 12*(q/12) ≤ q := by
  have hz := h.high
  have hw := h.wide
  have hn := (h.first.slow_four h.prime hz hw h.drop).2.1
  omega

theorem shore_mass (c : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ n q, SlowLoss n z q → Shore z q →
      c*z*a z < a (9*(q/12)) := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp (scale_fourfold (16*c*9))
  filter_upwards [eventually_ge_atTop (9*w)] with z hz
  intro n q h he
  obtain ⟨ha,hb,hc,hd⟩ := h.shore_width
  have hn := h.first.binary.1
  have hi := h.high
  have hh := hw (q/12) (by omega) n _ _ _ h.first (by omega)
  have hv := h.shore_square (by omega) hc.le he
  have ht : 16*(c*z)*a (q/12) < a z :=
    calc
      _ ≤ 16*(c*(9*(q/12)))*a (q/12) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb))
      _ = 16*c*9*(q/12)*a (q/12) := by ring
      _ < _ := hh.trans_le (term_mono ha)
  apply Nat.lt_of_mul_lt_mul_right (a:=16*a (q/12))
  calc
    _ = (16*(c*z)*a (q/12))*a z := by ring
    _ ≤ a z*a z := Nat.mul_le_mul_right _ ht.le
    _ < _ := hv.trans_eq (by ring)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.SlowLoss.shore_width
#print axioms A211384Rounding.LastFall.shore_mass
