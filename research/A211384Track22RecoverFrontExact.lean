import A211384Track22RecoverFrontBill
import A211384Track22ActualSixGrid

/-!
# The one-unit drop when the modulus has at most two copies
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem full_price (hi : 3 ≤ i) (h₁ : b ≤ Q 2 (i-1)) (h₂ : Q 2 i < b)
    (hk : modulus i ≤ k*a q) (hl : (b+k-1)*a q ≤ a i) :
    Q 2 (i-1)-Q 2 i < k := by
  have hg := (Nat.lt_add_of_pos_right (positive (by decide : 0 < 2))).trans_le
    (immediate_cost (by decide : 0<2) hi le_rfl (h₂.trans_le h₁))
  by_contra! hc
  have hd : k*Q 2 (i-1) ≤ (Q 2 (i-1)-Q 2 i)*(b+k-1) := by
    rw [show b+k-1=k+(b-1) by omega,Nat.mul_add,Nat.mul_comm _ k]
    have hx := Nat.mul_le_mul hc (show Q 2 i ≤ b-1 by omega)
    rw [Nat.mul_sub]
    omega
  have hu := Nat.mul_le_mul_right (a q) hd
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm] at hu
  exact hg.not_ge ((Nat.mul_le_mul_left _ hk).trans (hu.trans (Nat.mul_le_mul_left _ hl)))

theorem FirstTilt.third_strict (h : FirstTilt n z (2*z) (3*q))
    (hb : 1 < b) (hl : b < z) (hv : 2*z ≤ 3*b) (hu : 2*b ≤ q) :
    Q 2 z < Q 3 q := by
  have hn := h.floor
  have hh := h.ternary_pre hb hu (by omega)
  have hx := Nat.mul_lt_mul_of_pos_left (PowerLoss.strict_index hl)
    (q_pos (by decide : 0 < 2) (by omega : 0 < z))
  rw [quot] at hx
  have hi := hx.trans_le (term_mono hv)
  rw [←quot 3 b] at hi
  exact (Nat.lt_of_mul_lt_mul_right hi).trans_le hh

theorem FirstTilt.third_exact (h : FirstTilt n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 2*((2*z+2)/3) ≤ q) (he : 2 ∣ a q) :
    Q 2 (3*q)+1 = Q 2 z ∧ Q 2 (3*q-1) = Q 2 z := by
  have hg := h.third_strict (by omega : 1 < (2*z+2)/3) (by omega) (by omega) hu
  have hm := Nat.mul_le_mul_right (a q) (half_price hp he)
  rw [pitch (by decide) hp.pos] at hm
  have hv := Nat.mul_le_mul_right (a q) (show Q 2 z+2-1 ≤ Q 3 q by omega)
  rw [quot] at hv
  obtain ⟨_,hd,hj,_⟩ := h.binary (by omega)
  have hh := full_price (by omega) hj hd hm hv
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.full_price
#print axioms A211384Rounding.LastFall.FirstTilt.third_strict
#print axioms A211384Rounding.LastFall.FirstTilt.third_exact
