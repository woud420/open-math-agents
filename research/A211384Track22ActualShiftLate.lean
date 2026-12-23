import A211384Track22ActualShiftInterior

/-!
# Choosing an admissible multiple within one or two steps of the endpoint
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem shift_coefficient_close (hp : 2 ≤ p) (hq : 2*(2*p+1)*(2*p+1) ≤ q) :
    ∃ u, 0 < u ∧ (p≠2 ∨ ¬2 ∣ u) ∧ 2*p*u ≤ q-2 ∧ q ≤ (2*p+1)*u := by
  have ht := Nat.mul_le_mul_right (2*p+1) (show 2 ≤ 2*(2*p+1) by omega)
  have hq' := ht.trans hq
  let t := (q-2)/(2*p)
  have hw : 2*p*t ≤ q-2 := Nat.mul_div_le ..
  have hv := Nat.div_add_mod (q-2) (2*p)
  change 2*p*t + _ = _ at hv
  have hr := Nat.mod_lt (q-2) (show 0 < 2*p by omega)
  let u := if 2 ∣ t then t-1 else t
  have h₁ : u ≤ t ∧ t ≤ u+1 ∧ ¬2 ∣ u := by
    have h₂ : 1 ≤ t := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    unfold u
    split <;> omega
  have h₂ : 2*p*u ≤ 2*p*t := Nat.mul_le_mul_left _ h₁.1
  have h₃ := Nat.mul_le_mul_left (2*p) h₁.2.1
  rw [Nat.mul_add,Nat.mul_one] at h₃
  have h₄ : q ≤ (2*p+1)*u := by
    by_contra! he
    have h₆ := Nat.mul_le_mul_left (2*p) (show u ≤ 2*(2*p+1)-1 by
      rw [Nat.add_mul,Nat.one_mul] at he
      omega)
    rw [Nat.mul_sub (2*p),Nat.mul_one,Nat.mul_left_comm (2*p) 2,
      Nat.mul_comm (2*p) (2*p+1)] at h₆
    rw [Nat.mul_assoc 2,Nat.mul_add (2*p+1) (2*p),Nat.mul_one] at hq
    omega
  exact ⟨u,by omega,.inr h₁.2.2,h₂.trans hw,h₄⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.shift_coefficient_close
