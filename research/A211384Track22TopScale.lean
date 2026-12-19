import A211384Track22DebtFail

/-!
# Greedy multiplier and the available fraction in the shared rounding test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem top_multiplier (hp : 1<p) (hq : 1<q) (hz : 3≤z) :
    multiplier (p*q*z)*C p q z=H p q z := by
  have hu : 0<p*q*z := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  apply Nat.eq_of_mul_eq_mul_right (pair_pos (by omega : 0<p) (by omega : 0<q) (by omega : 0<z))
  rw [top_value hp hq hz,Nat.mul_assoc,C,Nat.div_mul_cancel (pair_mod hp hq (by omega)),
    multiplier_eq hu]

theorem mul_pos_of_step (hn : 0<n) : 0<multiplier n := by
  apply Nat.pos_of_mul_pos_right (b:=modulus n)
  rw [multiplier_eq hn]
  exact positive hn

def slots (p q z : Nat) := (G p q z-1)/C p q z

theorem Crossing.slots_ge (h : Crossing p q z) :
    multiplier (p*q*z)≤slots p q z := by
  have hc : 0<C p q z := by
    apply Nat.pos_of_mul_pos_right (b:=L p q z)
    rw [C,Nat.div_mul_cancel (pair_mod h.hp h.hq (by have := h.hz;omega))]
    exact modulus_pos _
  apply Nat.le_of_mul_le_mul_right _ hc
  rw [top_multiplier h.hp h.hq h.hz]
  exact top_bound h.hp h.hq h.hz h.drop

theorem Crossing.available (h : Crossing p q z) :
    (slots p q z+1)*(G p q z-T p q z) ≤ G p q z := by
  have ht := (drop_iff h.hp h.hq h.hz).mp h.drop
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have hc : 0<C p q z := by
    apply Nat.pos_of_mul_pos_right (b:=L p q z)
    rw [C,Nat.div_mul_cancel (pair_mod hp hq (by omega))]
    exact modulus_pos _
  have hv := (after_spec (u:=G p q z-1) hc).1
  have hh : T p q z≤G p q z := Nat.le_trans (Nat.div_mul_le_self ..) (Nat.sub_le ..)
  have hb : G p q z-T p q z≤C p q z := by unfold afterGrid at hv;unfold T;omega
  have h₁ : slots p q z*(G p q z-T p q z)≤T p q z := Nat.mul_le_mul_left _ hb
  rw [Nat.succ_mul]
  omega

end A211384Rounding
#print axioms A211384Rounding.top_multiplier
#print axioms A211384Rounding.mul_pos_of_step
#print axioms A211384Rounding.Crossing.slots_ge
#print axioms A211384Rounding.Crossing.available
