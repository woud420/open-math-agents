import A211384Track22RecoverScaleMargin

/-!
# Transferring record growth through a prefix before first contact
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.scale_iter_lower (h : FirstTie n z x y)
    (hi : 2 < i) (hn : 3^k*i < n) : Q 3 i^k*a i ≤ a (3^k*i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at hn
    have hq : Q 3 i ≤ Q 3 (3^k*i) := by
      cases k with
      | zero => simp
      | succ k =>
        have he : 2*i ≤ 3^(k+1)*i :=
          Nat.mul_le_mul_right i ((by decide : 2 ≤ 3^1).trans
            (Nat.pow_le_pow_right (by decide) (by omega)))
        exact Nat.le_of_succ_le (h.lower_odd le_rfl hi he hn)
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
    exact (Nat.mul_le_mul hq (ih (by omega))).trans_eq (quot _ _)

theorem FirstTie.scale_iter_upper (h : FirstTie n z x y)
    (hp : 2 ≤ p) (hi : 2 < i) (ht : 3*(p^k*i) ≤ t) (hn : p*t < n) :
    a (p^k*i) ≤ Q p t^k*a i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at ht
    have hu : 3*(p^k*i) ≤ t :=
      (Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left _ (by omega : 0 < p))).trans ht
    have hv : 2 < p^k*i := hi.trans_le
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < p)))
    have hq := h.lower hp hv hu hn
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc,←quot]
    exact Nat.mul_le_mul (Nat.le_of_succ_le hq) (ih hu)

theorem FirstTie.scale_transfer (h : FirstTie n z x y)
    (hp : 2 ≤ p) (hi : 2 < i) (hb : b=2 ∨ b=3)
    (he : 3^u ≤ p^v) (ht : 3*(p^v*i) ≤ t) (hn : p*t < n) :
    Q b i^u ≤ Q p t^v := by
  have htn := (Nat.le_mul_of_pos_left _ (by omega : 0 < p)).trans_lt hn
  have h₁ := Nat.mul_le_mul_right i he
  have h₂ : Q b i ≤ Q 3 i := by
    apply Nat.le_of_mul_le_mul_right _ (positive (show 0 < i by omega))
    rw [quot,quot]
    exact term_mono (Nat.mul_le_mul_right _ (by omega))
  apply Nat.le_of_mul_le_mul_right _ (positive (show 0 < i by omega))
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₂ _)).trans
    ((h.scale_iter_lower hi (by omega : 3^u*i<n)).trans
      ((term_mono h₁).trans (h.scale_iter_upper hp hi ht hn)))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.scale_iter_lower
#print axioms A211384Rounding.LastFall.FirstTie.scale_iter_upper
#print axioms A211384Rounding.LastFall.FirstTie.scale_transfer
