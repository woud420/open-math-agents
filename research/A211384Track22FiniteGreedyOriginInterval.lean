import A211384Track22FiniteGreedyOriginEffective
import A211384Track22OriginCornerRise

/-!
# A rational interval determined by the term before the final step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginInterval (p q z x y : Nat) :=
  0<y ∧ a (p*q*z-1)*y<value p q z*x ∧
    value p q z*x≤(a (p*q*z-1)+modulus (p*q*z))*y

theorem origin_interval_exact {V M A : Nat}
    (h₁ : 0<y) (h₂ : 0<v) (h₃ : A*y<V*x) (h₄ : V*x≤(A+M)*y)
    (h₅ : A*v<V*u) (h₆ : V*u≤(A+M)*v) (hw : y*v*M≤V) : x*v=u*y := by
  have h₇ := Nat.mul_lt_mul_of_pos_right h₃ h₂
  have h₈ := Nat.mul_lt_mul_of_pos_right h₅ h₁
  have h₉ := Nat.mul_le_mul_right v h₄
  have h₁₀ := Nat.mul_le_mul_right y h₆
  rw [Nat.mul_assoc,Nat.mul_assoc] at h₇
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm v y] at h₈
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.add_mul] at h₉
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm v y,Nat.add_mul] at h₁₀
  rw [Nat.mul_comm] at hw
  rcases lt_trichotomy (x*v) (u*y) with he|he|he
  · have hv := Nat.mul_le_mul_left V (show x*v+1≤u*y from he)
    rw [Nat.mul_add,Nat.mul_one] at hv
    omega
  · exact he
  have hv := Nat.mul_le_mul_left V (show u*y+1≤x*v from he)
  rw [Nat.mul_add,Nat.mul_one] at hv
  omega

theorem Peak.origin_interval (h : Peak p q z) :
    OriginInterval p q z (riseNum p q z) (lossDiv p q z) := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  have hn : 3≤p*q*z := by
    have h₁ := Nat.mul_le_mul h.pair.left.large h.pair.right.large
    have h₂ := Nat.le_mul_of_pos_right (p*q) hz
    omega
  have he : value p q z*riseNum p q z=a (p*q*z)*lossDiv p q z := by
    rw [value,riseNum,lossDiv,Nat.mul_assoc p q,←quot p (q*z)]
    apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left (Q p (q*z)) (q_pos hp hz))
    rw [Nat.mul_assoc,Nat.mul_assoc, Nat.gcd_comm (Q p z),residual_mul,
      Nat.gcd_comm (Q p (q*z)),Nat.mul_assoc (_*_ ) (residual ..),residual_mul]
    ac_rfl
  have hl := loss_pos hp hz (q:=q)
  rw [OriginInterval,he]
  have hv := gap (Nat.sub_le (p*q*z) 1)
  exact ⟨hl,Nat.mul_lt_mul_of_pos_right (by omega) hl,Nat.mul_le_mul_right _ (step_le hn)⟩

end A211384Rounding
#print axioms A211384Rounding.origin_interval_exact
#print axioms A211384Rounding.Peak.origin_interval
