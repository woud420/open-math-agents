import A211384Track22FiniteRungBandJump

/-!
# Applying the reset test to the base itself for every prime pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.rung_band_clear (h : Peak p q (r*x)) (hz : 27≤r*x)
    (hs : (test p q (r*x)).oneSided (a (r*x-1)+2)) (hf : (test p q (r*x)).fits (a (r*x-1)+2))
    (hh : a (r*x-1)<2*(slots p q (r*x)+1))
    (hp : IsPrime r) (hx : 1<x) (hk : 0<k) (hr : r≤v) (ht : rungStretch r k≤r*v)
    (hb : ∀ s∈x.primeFactors,s=r ∨ v<s) :
    RungPanel x v (rungStretch r k) k ∧
      (3*multiplier (p*q*(r*x))≤a (Nat.sqrt x) → RungPanel x v (rungStretch r k) (2*k)) := by
  have hn := Nat.le_mul_of_pos_left (r*x) (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  have hv := h.high_slot (by omega) hs hf hh
  have ha := (h.step_resets (by omega) (by omega) hs hf).1
  refine ⟨h.before.rung_band_square hp hx hn hv.2.1 hk hr ht ha hb (by
    rw [ha];exact h.modulus_square_high hz hs hf hh),?_⟩
  intro hm
  exact h.before.rung_band_jump hp hx hn hv.2.1 hk hr ht ha (b:=1)
    (fun s hu hv hs=>False.elim (Nat.not_lt_of_ge hv ((hb s hu).resolve_left hs)))
    (by decide) (by decide : 0<2) (h.rung_grow hz hs hf hh) (by
      rw [Nat.mul_one]
      exact Nat.le_trans (Nat.pow_le_pow_left hm _) (Nat.pow_le_pow_right
        (positive (Nat.sqrt_pos.mpr (by omega))) (by omega)))

theorem Peak.rung_band_paid (h : Peak p q (r*x)) (hz : 27≤r*x)
    (hs : (test p q (r*x)).oneSided (a (r*x-1)+2)) (hf : (test p q (r*x)).fits (a (r*x-1)+2))
    (hh : a (r*x-1)<2*(slots p q (r*x)+1))
    (hp : IsPrime r) (hx : 1<x) (hk : 0<k) (hr : r≤v) (ht : rungStretch r k≤r*v)
    (hb : ∀ s∈x.primeFactors,s≤v → s≠r → a (r*(x/s))∣b*a x) (hb' : 0<b)
    (hm : 3*multiplier (p*q*(r*x))*b≤a (Nat.sqrt x)) :
    RungPanel x v (rungStretch r k) (2*k) := by
  have hn := Nat.le_mul_of_pos_left (r*x) (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  have hv := h.high_slot (by omega) hs hf hh
  have ha := (h.step_resets (by omega) (by omega) hs hf).1
  exact h.before.rung_band_jump hp hx hn hv.2.1 hk hr ht ha hb hb'
    (by decide : 0<2) (h.rung_grow hz hs hf hh) (by
      exact Nat.le_trans (Nat.pow_le_pow_left hm _) (Nat.pow_le_pow_right
        (positive (Nat.sqrt_pos.mpr (by omega))) (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Peak.rung_band_clear
#print axioms A211384Rounding.Peak.rung_band_paid
