import A211384Track22CofaceReflect
import A211384Track22Dyadic

/-!
# Fitting repeated binary comparisons below the projected peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.binary_reflect_power (h : Peak p q (2*x)) (hx : 1<x)
    (hp : p≠2) (hk : 2^(k+1)*(p+1)≤p*q+1) :
    Q 2 x^(k+1)<Q q x := by
  have he := h.pair.left.large
  have ha := h.pair.right.large
  have hu := Nat.mul_lt_mul_of_pos_left (lt_index (by decide : 1<2) (by omega : 0<x))
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  rw [Nat.mul_assoc p q x] at hu
  have h₁ := h.before.repeat_odd hx (by omega : 0<2*p+1) (by omega) (m:=k)
    (by
      have hw := Nat.mul_le_mul_right x hk
      rw [Nat.pow_succ,Nat.mul_assoc (2^k),Nat.succ_mul (p*q)] at hw
      rw [←Nat.mul_assoc,show 2*p+1+1=2*(p+1) by omega]
      rw [Nat.mul_assoc p q] at hw
      exact hw) hu
  have h₂ := Nat.mul_le_mul_right (a (q*x)) (h.joint_project (by decide) (.inl hp) (by omega))
  rw [quot] at h₂
  have h₃ : a (p*(2*x))<a ((2*p+1)*x) := by
    have hw : p*(2*x)<(2*p+1)*x := by
      rw [Nat.succ_mul (2*p),Nat.mul_assoc,Nat.mul_left_comm];omega
    have := gap (Nat.le_of_lt hw)
    omega
  have h₄ := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₃
    (Nat.pow_pos (q_pos (by decide) (by omega)))) (Nat.le_trans h₁ h₂)
  apply Nat.lt_of_mul_lt_mul_left (a:=Q p (2*x))
  apply Nat.lt_of_mul_lt_mul_right (a:=a x)
  rw [Nat.pow_succ,Nat.mul_assoc (Q p ..),Nat.mul_assoc (Q p ..),quot q,
    Nat.mul_assoc (Q 2 x^k),quot 2,Nat.mul_left_comm (Q p ..),quot p]
  exact h₄

end A211384Rounding
#print axioms A211384Rounding.Peak.binary_reflect_power
