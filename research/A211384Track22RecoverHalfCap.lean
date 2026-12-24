import A211384Track22RecoverHalfLift

/-!
# A bound on capped decreases using the actual jump
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem jump_fee_cap {S : Finset ℕ} (hi : x < i) (hh : 3 ≤ i)
    (hs : i ∈ S) (hp : 0 < p) (hc : 0 < c) (hb : c*(a i-a (i-1)) ≤ a i) :
    c*downFee S p x i ≤ Q p x := by
  have he : downScale S p x i = downScale S p x (i-1) := by
    have ht := down_scale_step (S:=S) (by omega : x ≤ i-1) p
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i),if_neg (by tauto)] at ht
    exact ht
  have h₁ : c*(Q p (i-1)-Q p i) ≤ Q p (i-1) := by
    by_cases hd : Q p i < Q p (i-1)
    · have hx := drop_relative hp hh (le_refl _) hd
      have hr : c*((Q p (i-1)-Q p i)*a i) ≤ Q p (i-1)*a i := (Nat.mul_le_mul_left c hx.le).trans (by
        rw [Nat.mul_left_comm c (Q p (i-1))]
        exact Nat.mul_le_mul_left _ hb)
      rw [←Nat.mul_assoc] at hr
      exact Nat.le_of_mul_le_mul_right hr (positive (by omega : 0 < i))
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero]
    omega
  unfold downFee downLevel
  apply down_cap hc
  rw [he,←Nat.mul_sub,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ h₁


theorem FirstTie.extra_cube (h : FirstTie n z x y) (hi : 8838 ≤ i) (hn : i < n) :
    8*i^2*i ≤ a i := by
  let b := i/2
  have hb : 4419 ≤ b := by unfold b;omega
  have hd : 2*b ≤ i ∧ i ≤ 3*b := by unfold b;omega
  have hh := h.lower (by decide : 2 ≤ 2) (by decide : 2 < 1473)
    (by omega : 3*1473 ≤ b) (by omega)
  have hg := double_record
  have hl := Nat.mul_le_mul (by omega : 216 ≤ Q 2 b)
    (h.prior.small_cube (by omega : 324 ≤ b) (by omega))
  rw [quot] at hl
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hd.2 2)) hd.2
  exact hm.trans ((by ring_nf; exact le_refl _ : 8*(3*b)^2*(3*b) ≤
    216*(b*b*b)).trans (hl.trans (term_mono hd.1)))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.jump_fee_cap
#print axioms A211384Rounding.LastFall.FirstTie.extra_cube
