import A211384Track22ActualUse
import A211384Track22FinitePowerSquareNeighbor

/-!
# A small gap between two earlier terms forces the upper offset to be one
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem conjugate_criterion (hd : d ≤ x) (he : y ∣ x^2-1) (hx : 1 ≤ x)
    (hm : y ∣ (x-d)*(x+i)) (hd' : 1 < d) (hi : 0 < i)
    (hl : (d^2-1)*(i^2-1) < y) : i = 1 := by
  have hc : (x-d)*(x+i) ≡ 0 [MOD y] := Nat.modEq_zero_iff_dvd.mpr hm
  have hq := hc.mul (Nat.ModEq.refl ((x+d)*(x-i)))
  by_cases ht : i ≤ x
  · rw [Nat.zero_mul,show (x-d)*(x+i)*((x+d)*(x-i)) =
        (x^2-d^2)*(x^2-i^2) by
          rw [Nat.mul_mul_mul_comm, Nat.mul_comm (x-d), ← Nat.sq_sub_sq, ← Nat.sq_sub_sq]] at hq
    have sub_sign (b : ℕ) (hb : 1 ≤ b) (hu : b ≤ x) :
        (x^2-b^2)+(b^2-1) ≡ 0 [MOD y] := by
      rw [←Nat.add_sub_assoc (show 1 ≤ b^2 by rw [sq]; exact Nat.mul_pos hb hb),
        Nat.sub_add_cancel (Nat.pow_le_pow_left hu 2)]
      exact Nat.modEq_zero_iff_dvd.mpr he
    have hdv := sub_sign d (by omega) hd
    have hiv := sub_sign i hi ht
    have h₁ := (hdv.mul (Nat.ModEq.refl (x^2-i^2)))
    rw [Nat.add_mul,Nat.zero_mul] at h₁
    have h₂ := (Nat.ModEq.refl (d^2-1)).mul hiv
    rw [Nat.mul_add,Nat.mul_zero] at h₂
    have h₃ := (h₁.symm.trans (hq.add (Nat.ModEq.refl _)))
    rw [Nat.zero_add] at h₃
    have h₄ := (h₃.add (Nat.ModEq.refl ((d^2-1)*(i^2-1)))).trans h₂
    rw [Nat.zero_add] at h₄
    have h₅ := h₄.eq_of_lt_of_lt hl (by omega)
    have hv : 4 ≤ d^2 := Nat.pow_le_pow_left hd' 2
    by_contra! hu
    have : 4 ≤ i^2 := Nat.pow_le_pow_left (show 2 ≤ i by omega) 2
    have := Nat.mul_pos (show 0 < d^2-1 by omega) (show 0 < i^2-1 by omega)
    omega
  have hz : 0 < x^2-1 := by
    have : 4 ≤ x^2 := Nat.pow_le_pow_left (show 2 ≤ x by omega) 2
    omega
  have hv := Nat.le_of_dvd hz he
  have hdv : 4 ≤ d^2 := Nat.pow_le_pow_left hd' 2
  have h₁ := Nat.pow_le_pow_left (show x ≤ i by omega) 2
  have h₂ := Nat.le_mul_of_pos_left (i^2-1) (show 0 < d^2-1 by omega)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.conjugate_criterion
