import A211384Track22OriginCornerNumerator
import A211384Track22TopScale

/-!
# Exact slot count from the coprime fraction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_num_cross (hp : 1<p) (hq : 0<q) (hz : 0<z) :
    cornerNum p q z*Q p z=requirement p q z*K p (q*z) := by
  rw [corner_num_ratio hp hq hz,need_eq hp hq hz]
  generalize hv : K p (q*z)=v
  generalize hu : Q p z=u
  have hi := q_pos (Nat.zero_lt_of_lt hp) hz
  apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left v (by omega : 0<u))
  rw [Nat.mul_right_comm (residual v u),Nat.mul_right_comm (residual u v),residual_mul,
    Nat.gcd_comm u v,residual_mul,Nat.mul_comm]

theorem corner_num_slots (hp : 1<p) (hq : 1<q) (hz : 0<z) :
    slots p q z*cornerNum p q z<requirement p q z ∧
    requirement p q z≤(slots p q z+1)*cornerNum p q z := by
  have hp' := Nat.zero_lt_of_lt hp
  have hq' := Nat.zero_lt_of_lt hq
  have hg : 0<G p q z := Nat.gcd_pos_of_pos_left _ (q_pos hp' hz)
  have hv : C p q z*Q p z=G p q z*K p (q*z) := by
    apply Nat.eq_of_mul_eq_mul_right (positive (Nat.mul_pos hq' hz))
    rw [Nat.mul_assoc (G ..),pitch hp (Nat.mul_pos hq' hz),←Nat.mul_assoc p q,
      ←Nat.div_mul_cancel (pair_mod hp hq hz),←quot q z,
      Nat.mul_assoc (C ..) (Q p z),←Nat.mul_assoc (Q p z),←pair_eq,Nat.mul_left_comm]
    rfl
  have hc : 0<C p q z := by
    apply Nat.pos_of_mul_pos_right (b:=L p q z)
    rw [C,Nat.div_mul_cancel (pair_mod hp hq hz)]
    exact modulus_pos _
  have hh' : cornerNum p q z*G p q z=requirement p q z*C p q z := by
    apply Nat.eq_of_mul_eq_mul_right (q_pos hp' hz)
    rw [Nat.mul_assoc (requirement ..),hv,←Nat.mul_assoc,
      Nat.mul_right_comm (cornerNum ..),corner_num_cross hp hq' hz,Nat.mul_right_comm]
  have hn := corner_num_pos (p:=p) (q:=q) hz
  have h₁ : slots p q z*C p q z<G p q z :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) (by omega)
  have h₂ : G p q z≤(slots p q z+1)*C p q z := by
    unfold slots
    have := Nat.mod_lt (G p q z-1) hc
    have hv' := Nat.mod_add_div (G p q z-1) (C p q z)
    rw [Nat.mul_comm (C ..)] at hv'
    rw [Nat.add_mul,Nat.one_mul]
    omega
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=C p q z)
    rw [←hh',Nat.mul_comm (slots ..),Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left h₁ hn
  apply Nat.le_of_mul_le_mul_right _ hc
  rw [←hh',Nat.mul_comm (_+1),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h₂

end A211384Rounding
#print axioms A211384Rounding.corner_num_cross
#print axioms A211384Rounding.corner_num_slots
