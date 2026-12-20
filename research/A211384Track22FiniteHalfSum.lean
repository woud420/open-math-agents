import A211384Track22FiniteHalfOdd

/-!
# Summing a varying upper bound over the doubling interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem half_sum (hw : 2≤w) (hi : w≤ i) (he : i≤2*w)
    (hc : ∀ d, w<d → d≤ i → 8*d*modulus d≤c) :
    32*w^2*a i + (i^2+5*w^2)*c ≤ 32*w^2*a w + 6*w*i*c := by
  induction i,hi using Nat.le_induction with
  | base =>
    rw [Nat.pow_two]
    have h₁ : w*w+5*(w*w)=6*w*w := by ring
    rw [h₁]
  | succ i hi ih =>
    have h₁ := ih (by omega) (fun d hd hd' => hc d hd (by omega))
    have h₂ := hc (i+1) (by omega) (Nat.le_refl _)
    have h₃ := Nat.mul_le_mul_left (32*w^2) (step_le (by omega : 3≤ i+1))
    rw [Nat.add_sub_cancel,Nat.mul_add] at h₃
    have h₄ : 32*w^2+(2*i+1)*(8*(i+1))≤6*w*(8*(i+1)) := by
      have ha := Nat.mul_le_mul_left (i+1-w) he
      have hb := Nat.mul_le_mul_right w (by omega : w≤ i+1)
      have ht : (i+1-w)*(i+1)+w*(i+1)=(i+1)*(i+1) := by
        rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
      have hu : (i+1-w)*(2*w)+w*(2*w)=(i+1)*(2*w) := by
        rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
      nlinarith
    have h₅ : 32*w^2*modulus (i+1)+(2*i+1)*c≤6*w*c := by
      have h₆ := Nat.mul_le_mul_right (modulus (i+1)) h₄
      rw [Nat.add_mul,Nat.mul_assoc (2*i+1),Nat.mul_assoc (6*w)] at h₆
      have ht := Nat.mul_le_mul_left (6*w-(2*i+1)) h₂
      rw [Nat.sub_mul,Nat.sub_mul] at ht
      have := Nat.mul_le_mul_right c (by omega : 2*i+1≤6*w)
      omega
    have ha : ((i+1)^2+5*w^2)*c=(i^2+5*w^2)*c+(2*i+1)*c := by ring
    rw [ha,Nat.mul_succ (6*w),Nat.add_mul (6*w*i)]
    omega

theorem half_sum_full (hw : 2≤w)
    (hc : ∀ d, w<d → d≤2*w → 8*d*modulus d≤c) :
    32*a (2*w) ≤ 32*a w+3*c := by
  have hh := half_sum hw (by omega) (Nat.le_refl _) hc
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0<w) (n:=2))
  nlinarith only [hh]

end A211384Rounding
#print axioms A211384Rounding.half_sum
#print axioms A211384Rounding.half_sum_full
