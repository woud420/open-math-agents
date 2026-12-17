import A211384SuperTripleOffsetPower

/-!
# Every fixed exponent with denominator two eventually fails
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

theorem two_growth (hy : 0<y) : 2*a y≤a (2*y) := by
  have h := increasing (show y<2*y by omega)
  have hv : 1<Q 2 y := Nat.lt_of_mul_lt_mul_right
    (show 1*a y<Q 2 y*a y by rwa [one_mul,mul_Q])
  exact (Nat.mul_le_mul_right _ hv).trans_eq (mul_Q ..)

theorem near (k : ℕ) (hy : 0<y) (hx : 2*y≤x)
    (hh : (2*k+1)*x≤(2*k+2)*(2*y)) : x^k*a y < (2*y)^k*a x := by
  have hx' : 0<x := by omega
  have h : (2*k+2)*(2*y)≤(2*k+2)*x := Nat.mul_le_mul_left _ hx
  have hd : k*(x-2*y)*2 < x := by
    have hs := Nat.sub_add_cancel hx
    nlinarith [congrArg (fun w => 2*k*w) hs]
  have he : x^k < 2*(2*y)^k := by
    by_cases hk : k=0
    · simp [hk]
    have h₁ := (Nat.mul_lt_mul_of_pos_right hd (show 0<x^(k-1) by positivity))
    have h₂ : x^k≤(2*y)^k+k*(x-2*y)*x^(k-1) := by
      clear hd h hh h₁ hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ,pow_succ,Nat.add_sub_cancel]
        calc
          _ = x^k*(2*y)+x^k*(x-2*y) := by rw [←mul_add,Nat.add_sub_of_le hx]
          _ ≤ ((2*y)^k+k*(x-2*y)*x^(k-1))*(2*y)+x^k*(x-2*y) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
          _ ≤ (2*y)^k*(2*y)+k*(x-2*y)*x^k+x^k*(x-2*y) := by
            rw [add_mul]
            apply Nat.add_le_add_right
            apply Nat.add_le_add_left
            by_cases h₃ : k=0
            · simp [h₃]
            have h₄ : x^(k-1)*(2*y)≤x^k := by
              exact (Nat.mul_le_mul_left _ hx).trans_eq
                (by rw [←pow_succ,Nat.sub_add_cancel (by omega)])
            rw [mul_assoc]
            exact Nat.mul_le_mul_left _ h₄
          _ = _ := by ring
    rw [←pow_succ',Nat.sub_add_cancel (by omega),mul_right_comm _ 2] at h₁
    omega
  have hh' := (two_growth hy).trans (increasing.monotone hx)
  exact (Nat.mul_lt_mul_of_pos_right he (hy.trans_le (increasing.id_le _))).trans_le (by
    rw [mul_comm 2,mul_assoc];exact Nat.mul_le_mul_left _ hh')

theorem endpoint (k : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, 0<y → y<x → x^k*a y < (2*y)^k*a x := by
  filter_upwards [uniform 1 k (v:=2*k+1) (u:=2*(2*k+2)) (by omega) (by omega),
    eventually_gt_atTop 0] with x h hx y hy hxy
  rcases lt_or_ge x (2*y) with hl|hl
  · apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl.le _))
    exact Nat.mul_lt_mul_of_pos_left (increasing hxy) (by positivity)
  rcases le_total ((2*k+1)*x) ((2*k+2)*(2*y)) with h₁|h₁
  · exact near k hy hl h₁
  have ht := h y hy (by rw [show 2*(2*k+2)*y=(2*k+2)*(2*y) by ring];exact h₁)
  rw [one_mul] at ht
  exact ht.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.near
#print axioms SuperGrowth.Triple.Offset.endpoint
