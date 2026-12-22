import A211384Track22ActualCover

/-!
# A whole interval of strict comparisons before the first loss
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem switch_products (p q b : ℕ) (hb : 0 < b) :
    Q p (q*b)*Q q b = Q q (p*b)*Q p b := by
  apply Nat.eq_of_mul_eq_mul_right (positive hb)
  rw [Nat.mul_assoc,Nat.mul_assoc,quot,quot,quot,quot,Nat.mul_left_comm]

theorem FirstTilt.climb (h : FirstTilt n z (3*z) (3*z))
    (hb : z < b) (hu : 2*b ≤ 3*z) (ht : 2*z ≤ p*b) (hv : p*b < 3*z) :
    Q p b < Q p (3*b) ∧
      (Q 3 z-Q 3 (3*z))*Q p b ≤ (Q p (3*b)-Q p b)*Q 3 (3*z) := by
  have hz := h.base
  have hn := h.square_three.1
  have hp : 0 < p := by by_contra! he; rw [show p=0 by omega,Nat.zero_mul] at ht; omega
  have hh := h.ternary_pre hz ht (by omega)
  have hb' := h.after_three hb hu
  have he := Nat.mul_le_mul_right (Q p b) hh
  rw [←switch_products p 3 b (by omega)] at he
  have ha := he.trans (Nat.mul_le_mul_left _ hb')
  have hd := h.twin_three.2.1
  have hl := (Nat.mul_lt_mul_of_pos_right hd (q_pos hp (by omega : 0 < b))).trans_le ha
  rw [Nat.mul_comm (Q 3 (3*z))] at hl
  refine ⟨Nat.lt_of_mul_lt_mul_right hl,?_⟩
  rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm (Q p b) (Q 3 (3*z))]
  exact Nat.sub_le_sub_right ha _

theorem FirstTilt.across (h : FirstTilt n z (3*z) (3*z))
    (hb : z < b) (hu : 2*b < 3*z) :
    Q 2 b < Q 2 (3*b) ∧ Q 2 b ≤ Q 2 (3*b+1) ∧
      (Q 2 (3*b+1) = Q 2 b → a b < a (3*b+1)-a (3*b) ∧ a b < modulus (3*b+1)) := by
  have hn := h.square_three.1
  have hz := h.base
  have hl := (h.climb hb hu.le (by omega) hu).1
  refine ⟨hl,h.binary_pre (by omega) (by omega) (by omega),?_⟩
  intro he
  have ht : Q 2 b + 1 ≤ Q 2 (3*b+1-1) := by rw [Nat.add_sub_cancel]; exact hl
  have hc := cost (by decide : 0 < 2) (by omega : 3 ≤ 3*b+1) ht he.le
  rw [Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul] at hc
  have hv := term_mono (by omega : 2*b ≤ 3*b)
  rw [←quot 2 b] at hv
  have hp := positive (by decide : 0 < 2)
  have hu' : Q 2 b * a b < Q 2 b * (a (3*b+1)-a (3*b)) := by
    rw [Nat.mul_sub]; omega
  have := Nat.lt_of_mul_lt_mul_left hu'
  have hs := step_le (by omega : 3 ≤ 3*b+1)
  rw [Nat.add_sub_cancel] at hs
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.switch_products
#print axioms A211384Rounding.LastFall.FirstTilt.climb
#print axioms A211384Rounding.LastFall.FirstTilt.across
