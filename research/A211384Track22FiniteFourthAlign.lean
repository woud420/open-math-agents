import A211384Track22OriginFourthLocate
import A211384Track22FiniteEqualRate

/-!
# A necessary near-multiple and a denominator bound for unequal sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def FourthAligned (p q z : Nat) :=
  let P := Q p (z-1)
  let D := Q p z
  let R := a (Nat.sqrt z)
  let Y := a (z-1)
  let m := multiplier (p*q*z)
  Q q z*Y<6*Q q (z-1) ∧
    ∃ u, 2≤u ∧ u*R<20*m*Y ∧ FourthWindow P D R m u ∧
      (D*u=P ∨ R<72*m*residual D P)

theorem Peak.fourth_align_left (h : Peak p q z) (hz : 27≤z)
    (hs : ridgeBound (a (p*z-1)) (a (q*z-1)) (K p z) (K q z)
      ((test p q z).first (a (z-1)+2)) (T p q z) ((test p q z).left))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : z.primeFactors.card≤8) : FourthAligned p q z := by
  have hy := step_base_size (by omega : 26≤z)
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos hp hq)
  have hm := h.before.delete_modulus h.base hn (h.high_slot (by omega) (.inl hs) hf hh).2.1
    (by omega : z.primeFactors.card≤2*2+4) (by decide)
  rw [←(h.step_resets (by omega) (by omega) (.inl hs) hf).1] at hm
  have hr := (h.fourth_left hz hs hf hh).1
  have hb := fourth_transfer (by omega : 0<a (z-1)) (q_pos hp (by omega : 0<z-1))
    (by omega : a (z-1)≤3*slots p q z) hr (h.crossing (by omega)).before_product
    (origin_slots_upper (h.crossing (by omega))) hm
  have hc := h.fourth_close hz hs hf hh
  obtain ⟨u,hu⟩ := hc.2.1
  rw [hu] at hc
  have hk := q_pos hp (by omega : 0<z)
  have hx := positive (Nat.sqrt_pos.mpr (by omega : 0<z))
  obtain ⟨h₁,h₂,h₃⟩ := hc.window (by omega) hk hx hb
  refine ⟨hr,u,h₁,h₂,h₃,?_⟩
  by_cases he : Q p z*u=Q p (z-1)
  · exact .inl he
  right
  by_contra! hg
  have hf' := fourth_diff hk hc.2.1 hc.2.2.1 hc.2.2.2 he
  have := h.nine_both hz (.inl hs) hf hh hf' hr (by
    rw [show 3*multiplier (p*q*z)*(4*residual (Q p z) (Q p (z-1))*6)=
      72*multiplier (p*q*z)*residual (Q p z) (Q p (z-1)) by
        rw [show 72=3*4*6 by decide]; ac_rfl]
    exact hg)
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.fourth_align_left
