import A211384Track22RecoverDownWeighted

/-!
# Capping the running quotient preserves each relative charge
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem down_cap (hc : 0 < c) (hh : c*(u-v) ≤ u) (m : ℕ) :
    c*(min m u-min m v) ≤ m := by
  by_cases he : m ≤ v
  · rw [min_eq_left he,Nat.sub_eq_zero_of_le (min_le_left ..),Nat.mul_zero]
    omega
  rw [min_eq_right (by omega : v ≤ m)]
  rcases le_total u m with hl|hl
  · rw [min_eq_right hl]
    omega
  rw [min_eq_left hl]
  have hm := Nat.mul_le_mul_left c hl
  have ht := Nat.le_mul_of_pos_left (u-m) hc
  rw [Nat.mul_sub] at ht hh ⊢
  omega

theorem down_fee_cap {S : Finset ℕ} (hi : x < i) (hh : 3 ≤ i)
    (hs : i ∈ S) (hp : 0 < p) (hc : 0 < c) (hb : c*modulus i ≤ a i) :
    c*downFee S p x i ≤ Q p x := by
  have he : downScale S p x i = downScale S p x (i-1) := by
    have ht := down_scale_step (S:=S) (by omega : x ≤ i-1) p
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i),if_neg (by tauto)] at ht
    exact ht
  have h₁ : c*(Q p (i-1)-Q p i) ≤ Q p (i-1) := by
    by_cases hd : Q p i < Q p (i-1)
    · have hx := drop_relative hp hh (le_refl _) hd
      have hm := step_le hh
      have ha := (Nat.mul_le_mul_left c (by omega : a i-a (i-1) ≤ modulus i)).trans hb
      have hr : c*((Q p (i-1)-Q p i)*a i) ≤ Q p (i-1)*a i := (Nat.mul_le_mul_left c hx.le).trans (by
        rw [Nat.mul_left_comm c (Q p (i-1))]
        exact Nat.mul_le_mul_left _ ha)
      rw [←Nat.mul_assoc] at hr
      exact Nat.le_of_mul_le_mul_right hr (positive (by omega : 0 < i))
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero]
    omega
  unfold downFee downLevel
  apply down_cap hc
  rw [he,←Nat.mul_sub,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ h₁

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.down_cap
#print axioms A211384Rounding.LastFall.down_fee_cap
