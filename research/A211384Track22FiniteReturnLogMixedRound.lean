import A211384Track22FiniteReturnLogBoth

/-!
# Ceiling argument for mixed charges
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_log_mix_round (hs : 1<s) (hu : s≤z)
    (hb : 4^5*2^8*(2^5*3^(5*k))^m≤(s-1)^8*z^7) :
    ∃ t, z-1≤2^t*(s-1) ∧ 4*2^m*3^(k*m+t)≤z^3 := by
  let y := z/(s-1)
  have hy := Nat.div_pos (by omega : s-1≤z) (by omega)
  let t := Nat.log 2 y+1
  have h₁ : z<2^t*(s-1) := by
    rw [←Nat.div_lt_iff_lt_mul (by omega : 0<s-1)]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have h₂ : 2^t*(s-1)≤2*z := by
    have h₃ := Nat.mul_le_mul_right (s-1) (Nat.pow_log_le_self 2 (by unfold y;omega : y≠0))
    have h₄ := Nat.div_mul_le_self z (s-1)
    unfold t
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_trans h₃ h₄)
  have hx := Nat.pow_le_pow_left h₂ 8
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm t] at hx
  have hh := Nat.pow_le_pow_left (by decide : 3^5≤2^8) t
  rw [←Nat.pow_mul,←Nat.pow_mul] at hh
  have hp := Nat.le_trans (Nat.mul_le_mul_right _ hh) hx
  have hc := Nat.mul_le_mul hb hp
  have h₅ : (4*2^m*3^(k*m+t))^5*(2^8*(s-1)^8)≤(z^3)^5*(2^8*(s-1)^8) := by
    rw [Nat.mul_pow (4*2^m),Nat.mul_pow 4,←Nat.pow_mul 2 m 5,Nat.mul_comm m 5,
      Nat.pow_mul 2,←Nat.pow_mul 3,Nat.mul_comm _ 5,Nat.mul_add,←Nat.mul_assoc 5 k m,
      Nat.pow_add,Nat.pow_mul _ (5*k) m]
    rw [Nat.mul_pow (2^5)] at hc
    rw [←Nat.pow_mul z,show 3*5=7+8 by decide,Nat.pow_add]
    exact Nat.le_trans (Nat.le_of_eq (by ring)) (Nat.le_trans hc (Nat.le_of_eq (by ring)))
  refine ⟨t,by omega,?_⟩
  apply Nat.le_of_not_lt
  intro ht
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_left ht (by decide : 5≠0))
    (Nat.le_of_mul_le_mul_right h₅ (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))))

end A211384Rounding
#print axioms A211384Rounding.return_log_mix_round
