import A211384Track22FiniteTieBoostCost

/-!
# Backward control of all prefix terms when a low quotient recurs often
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem TieBoost.absorb (h : TieBoost n b d k x) (hn : Prior n) (hb : 2≤b)
    (hd : 0<d) (hx : 2*x≤z) (hl : d≤2^s) (he : a z≤c*a d^t) (hz : 0<z)
    (hw : 2*(t*s)≤2^k) : a z ≤ c^2*b^(4*(t*s)) := by
  have h₁ := h.climb hn hb hd le_rfl hx hl
  have h₂ := Nat.pow_le_pow_left he (2^k)
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm t _,Nat.pow_mul (a d)] at h₂
  have h₃ := Nat.le_trans h₂ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _))
  rw [←Nat.pow_mul _ s,Nat.mul_comm s t,Nat.mul_pow] at h₃
  have h₄ := Nat.pow_le_pow_left h₃ 2
  rw [Nat.mul_pow,Nat.mul_pow (((b^2)^(2^k))^(t*s)),←Nat.pow_mul (a z) (t*s),
    Nat.mul_comm (t*s) 2] at h₄
  have hz := positive hz
  have h₅ := Nat.le_trans h₄ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hz hw)))
  rw [Nat.pow_two (a z^(2^k)),←Nat.mul_assoc _ _ (a z^(2^k))] at h₅
  apply (Nat.pow_le_pow_iff_left (Nat.two_pow_pos k).ne').mp
  apply Nat.le_trans (Nat.le_of_mul_le_mul_right h₅ (Nat.pow_pos hz))
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
  exact Nat.le_of_eq (by ring)

end A211384Rounding
#print axioms A211384Rounding.TieBoost.absorb
