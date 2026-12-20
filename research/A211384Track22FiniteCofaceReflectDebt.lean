import A211384Track22CofaceReflectAll
import A211384Track22FiniteGreedyOriginChain
import A211384Track22FiniteCofaceBackSix

/-!
# An earlier multiplier for every sufficiently small deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReflectDebt (q z r b : Nat) :=
  ∃ i, 0< i ∧ i∣z/r ∧ ¬originPiece q (a z) i∣b

theorem reflect_debt (hq : IsPrime q) (hx : 0<x) (hd : x∣z)
    (hn : x<2^n) (hb : 0<b) (hh : b^n<cofaceFree q z x) :
    ∃ i, 0< i ∧ i∣x ∧ ¬originPiece q (a z) i∣b := by
  by_contra! he
  have hf := origin_chain_pay hq hx hn (divides hd) he
  exact Nat.not_le_of_lt hh (Nat.le_of_dvd (Nat.pow_pos hb)
    ((residual_spec (positive (Nat.mul_pos (Nat.zero_lt_of_lt hq.large) hx))).mpr hf))

theorem Peak.reflect_all_high (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hr : 1<r) (hd : r∣z) (ho : p≠2 ∨ ¬2∣r) (hq : 3*r≤q ∨ r=2 ∧ 5≤q) :
    a (z-1)<cofaceFree q z (z/r) := by
  have ha := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at ha
  rcases hq with hq|⟨rfl,hq⟩
  · simpa only [Nat.pow_one,Nat.one_mul] using h.reflect_at_height (by omega) (k:=1)
      (b:=1) (by rw [Nat.one_mul];exact ha) hr hd ho hq
  obtain ⟨x,rfl⟩ := hd
  have hp : p≠2 := ho.resolve_right (by decide)
  rw [Nat.mul_div_cancel_left _ (by decide : 0<2)]
  have hv := h.reflect_factor (by omega) hp (k:=1)
    (by have := Nat.mul_le_mul_left p hq;have := h.pair.left.large;norm_num;omega)
  rw [Nat.pow_one] at hv
  apply lt_trans _ hv
  apply Nat.lt_of_mul_lt_mul_right (a:=a x)
  rw [quot]
  rw [Nat.pow_two] at ha
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono (by omega))) ha

theorem Peak.reflect_debt_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hr : 1<r) (hd : r∣z) (ho : p≠2 ∨ ¬2∣r) (hq : 3*r≤q ∨ r=2 ∧ 5≤q)
    (hn : z/r<2^n) (hb : 0<b) (hl : b^n≤a (z-1)) (he : ¬ReflectDebt q z r b) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have hx := Nat.div_pos (Nat.le_of_dvd (by omega : 0<z) hd) (by omega)
  exact he (reflect_debt h.pair.right hx (Nat.div_dvd_of_dvd hd) hn hb
    (lt_of_le_of_lt hl (h.reflect_all_high hz hs hf hh hr hd ho hq)))

end A211384Rounding
#print axioms A211384Rounding.reflect_debt
#print axioms A211384Rounding.Peak.reflect_all_high
#print axioms A211384Rounding.Peak.reflect_debt_descent
