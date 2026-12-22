import A211384Track22FinitePowerBandEnd

/-!
# Exact identity and gap for the scaled decrease

With J=uH−vc, the exact identity is
    uHD=uk+J(kX+D).
Since uk=Yc and X>Y, J>0 implies Jk²<c(HD−k).
-/

namespace A211384Rounding.PowerLoss

variable {X Y H c u v k D g : ℕ}

theorem Balance.identity (b : Balance X Y H c u v k D) :
    u*(H*D) = u*k+(u*H-v*c)*(k*X+D) := by
  have h := Nat.sub_add_cancel b.sign
  have h₁ := congrArg (fun a : ℕ => a*(k*X+D)) h
  rw [Nat.add_mul _ (v*c),b.cross] at h₁
  nlinarith only [h₁]

theorem Balance.rigid (b : Balance X Y H c u v k D)
    (he : v*c = u*H) : k = H*D ∧ v*D = Y := by
  have h := b.identity
  rw [he,Nat.sub_self,Nat.zero_mul,Nat.add_zero] at h
  have hk := Nat.eq_of_mul_eq_mul_left b.positives.1 h.symm
  have hv : v*D = Y := by
    apply Nat.eq_of_mul_eq_mul_right b.left_pos
    rw [Nat.mul_right_comm,he,← b.left,hk,Nat.mul_assoc]
  exact ⟨hk,hv⟩

theorem Balance.gap (b : Balance X Y H c u v k D)
    (hs : v*c < u*H) : (u*H-v*c)*k^2 < c*(H*D-k) := by
  have h := b.identity
  have hk := b.positives.2.1
  have h₂ : u*(H*D-k) = (u*H-v*c)*(k*X+D) := by rw [Nat.mul_sub];omega
  have h₃ := Nat.mul_lt_mul_of_pos_left
    (show k*Y < k*X+D by
      have := Nat.mul_lt_mul_of_pos_left (show Y < X by have := b.step;omega) hk
      omega) (Nat.sub_pos_of_lt hs)
  rw [← h₂] at h₃
  have h₄ := Nat.mul_lt_mul_of_pos_left h₃ hk
  rw [← Nat.mul_assoc k u,Nat.mul_comm k u,b.left] at h₄
  apply Nat.lt_of_mul_lt_mul_left (a:=Y)
  convert h₄ using 1 <;> ring

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.Balance.gap
