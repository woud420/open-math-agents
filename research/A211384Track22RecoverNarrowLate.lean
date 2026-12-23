import A211384Track22RecoverNarrowGrowth

/-!
# Two disjoint fast intervals separated by earlier product comparisons
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.bridge_energy (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hq : 150 ≤ q) (hs : 6*q ≤ y) (hm : modulus y ≤ b*a q) :
    dropAt z y * Q 2 q * a (3*q) * a z < b * a q * a (2*z) := by
  have hn := h.floor
  have hr := h.previous (by omega : 1 < q) (le_refl (2*q)) (le_refl (3*q))
    (by omega : 6*q < n) (by nlinarith)
  rw [←quot 2 q,Nat.mul_right_comm (Q 2 q)] at hr
  have ht := (Nat.le_of_mul_le_mul_right hr (positive (by omega))).trans (term_mono hs)
  have hh := (h.debit hy).2.trans_le (Nat.mul_le_mul_right _ hm)
  rw [Nat.mul_assoc (dropAt z y) (Q 2 q)]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)).trans_lt hh

theorem FirstTilt.fast_pair (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hq : 150 ≤ q) (hl : q ≤ z) (hs : 6*q ≤ y) (hm : modulus y ≤ 13*a q) :
    a z < 13*a q ∧ 24*a (3*q) ≤ 13*a (2*z) ∧ 3*q < 2*z ∧
      a (2*q)*a (3*q)*a z ≤ 13*a q^2*a (2*z) := by
  have hn := h.floor
  have hh := h.bridge_energy hy hq hs hm
  have hd := (h.loss_cost hy).1
  have hv := Nat.le_mul_of_pos_left (Q 2 q) hd
  have hu := (Nat.mul_le_mul (Nat.mul_le_mul_right (a (3*q)) hv) (term_mono hl)).trans_lt hh
  rw [Nat.mul_right_comm 13] at hu
  have hc := Nat.le_of_mul_le_mul_right hu.le (positive (by omega))
  have hg := h.by_two hq (by omega)
  rw [←quot 2 q] at hg
  have hk := (Nat.mul_le_mul_right _ (Nat.le_of_mul_le_mul_right hg
    (positive (by omega)))).trans hc
  refine ⟨(Nat.le_mul_of_pos_left _ hd).trans_lt (h.less_jump hy).2 |>.trans_le hm,hk,?_,?_⟩
  · by_contra! he
    have := term_mono he
    have := positive (by omega : 0 < 3*q)
    omega
  have ht := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hv)).trans hh.le
  have hx := Nat.mul_le_mul_right (a q) ht
  rw [←quot 2 q]
  rw [sq]
  convert hx using 1 <;> ac_rfl

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.bridge_energy
#print axioms A211384Rounding.LastFall.FirstTilt.fast_pair
