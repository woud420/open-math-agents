import A211384Track22FiniteCornerWitness
import A211384Track22FiniteSquareSlotHalf
import A211384Track22DebtSquare

/-!
# The common third-deletion obstruction after the greedy step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.third_loss (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hb : 0<b) :
    (¬lossDiv p q z∣b) ↔ ThirdWitness p q z (b*multiplier (p*q*z)) := by
  obtain ⟨he,ha,hb'⟩ := h.step_resets (by omega) (by omega) hs hf
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz' := Nat.zero_lt_of_lt h.base
  have hn := Nat.mul_pos (Nat.mul_pos hp hq) hz'
  have hm := Nat.pos_of_mul_pos_right (show 0<multiplier (p*q*z)*modulus (p*q*z) by
    rw [multiplier_eq hn];exact positive hn)
  rw [need_greedy hp hq hz',residual_spec (requirement_pos hp hq hz')]
  exact prime_cut_witness h.pair.left h.pair.right h.base he ha hb' (Nat.mul_pos hb hm)

theorem Peak.third_required (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2)) :
    ThirdWitness p q z (multiplier (p*q*z)) := by
  rw [←Nat.one_mul (multiplier _),←h.third_loss hz hs hf (by decide : 0<1)]
  exact fun hd=>Nat.not_le_of_gt h.big (Nat.le_of_dvd (by decide) hd)

theorem Peak.third_odd (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hx : a z≤8*(a (z-1)-1)) (hb : 0<b) (ho : ¬2∣b)
    (hsz : 3*b≤a (z-1)-1) :
    ThirdWitness p q z (b*multiplier (p*q*z)) := by
  rw [←h.third_loss hz hs hf hb]
  intro hd
  have hu := (h.near_half hz hs hf).resolve_right (by omega)
  have := positive (show 0<z-1 by omega)
  have he := hu.exact (b:=3) (by omega)
    (Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.le_of_dvd hb hd)) hsz)
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hw := (residual_spec (q_pos hp (by omega : 0<z))).mp hd
  rw [he] at hw
  exact ho (Nat.dvd_of_mul_dvd_mul_right (q_pos hp (Nat.mul_pos hq (by omega))) hw)

end A211384Rounding
#print axioms A211384Rounding.Peak.third_loss
#print axioms A211384Rounding.Peak.third_required
#print axioms A211384Rounding.Peak.third_odd
