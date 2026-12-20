import A211384Track22FiniteTieSupplyFloor

/-!
# A logarithmic comparison on any fixed multiplicative interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_supply_halves (hx : 1<x) (hy : 1<y) (he : x≤2^t*y) (hz : x≤z) :
    a x≤a y^((z.log2+2)^t) := by
  induction t generalizing x with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at he
    rw [Nat.pow_zero,Nat.pow_one]
    exact term_mono he
  | succ t ih =>
    by_cases hm : x≤y
    · exact Nat.le_trans (term_mono hm) (Nat.le_self_pow (by positivity) _)
    let u := (x+1)/2
    have hu : 1<u := by unfold u;omega
    have hh := tie_supply_half hx hu (by unfold u;omega)
    have h₁ : x≤a u^2 := by
      have ht := above hu
      rw [Nat.pow_two]
      exact Nat.le_trans (by unfold u;omega : x≤2*u) (Nat.mul_le_mul (by omega) ht.le)
    have h₂ := Nat.mul_le_mul h₁ (Nat.pow_le_pow_right (positive (by omega : 0<u))
      (five_log_mono (by omega) hz))
    rw [←Nat.pow_add,Nat.add_comm 2] at h₂
    rw [Nat.pow_succ',Nat.mul_assoc] at he
    rw [Nat.pow_succ, Nat.pow_mul]
    exact Nat.le_trans hh (Nat.le_trans h₂ (Nat.pow_le_pow_left
      (ih hu (by unfold u;omega) (by unfold u;omega)) _))

theorem tie_supply_log (hx : 1<x) (hy : 1<y) (he : x≤2^t*y) (hz : x≤z) :
    (a x).log2≤(z.log2+3)^(t+1)*(a y).log2 := by
  have h₁ := tie_supply_halves hx hy he hz
  have h₂ := Nat.pow_le_pow_left (Nat.lt_log2_self (n:=a y)).le ((z.log2+2)^t)
  rw [←Nat.pow_mul] at h₂
  have h₃ := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_trans (Nat.log2_self_le (positive (by omega : 0<x)).ne') (Nat.le_trans h₁ h₂))
  have h₄ : 1≤(a y).log2 :=
    (Nat.le_log2 (positive (by omega : 0<y)).ne').mpr (by have := above hy;omega)
  rw [Nat.pow_succ,Nat.mul_assoc]
  apply Nat.le_trans h₃
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
    (Nat.le_trans (by omega : (a y).log2+1≤2*(a y).log2)
      (Nat.mul_le_mul_right _ (by omega)))

end A211384Rounding
#print axioms A211384Rounding.tie_supply_halves
#print axioms A211384Rounding.tie_supply_log
