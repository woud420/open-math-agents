import A211384Track22FiniteOrbitStride

/-!
# Accounting for the odd multiplier after each tripling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
theorem orbit_scale_bound (ht : t≤512) (hj : 2^t*(j+6)≤3^t*9) : j≤2^303 := by
  have h₀ := Nat.pow_le_pow_left (by decide : 2≤3) (512-t)
  have h₁ := Nat.mul_le_mul h₀ hj
  rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,Nat.sub_add_cancel ht] at h₁
  exact le_trans (by omega : j≤j+6)
    (Nat.le_of_mul_le_mul_left (le_trans h₁ (by decide : 3^512*9≤2^512*2^303)) (by decide))

theorem orbit_scale_step (hj : 2^t*(j+6)≤3^t*9) :
    ∃ u, 3≤u ∧ ¬2∣u ∧ 3*j<2*u ∧ 2^(t+1)*(u+6)≤3^(t+1)*9 := by
  let u := 2*(3*j/4)+3
  have h₀ : 2*(u+6)≤3*(j+6) := by dsimp [u];omega
  refine ⟨u,by dsimp [u];omega,by dsimp [u];omega,by dsimp [u];omega,?_⟩
  rw [Nat.pow_succ,Nat.mul_assoc,Nat.pow_succ',Nat.mul_assoc]
  exact le_trans (Nat.mul_le_mul_left _ h₀)
    (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ hj)

theorem orbit_mul_step {e f g : Nat} (ht : e^(t+1)≤b^t*f)
    (hu : e*f≤b*g) : e^(t+1+1)≤b^(t+1)*g := by
  rw [Nat.pow_succ',Nat.pow_succ b,Nat.mul_assoc (b^t)]
  exact le_trans (Nat.mul_le_mul_left _ ht)
    (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ hu)

end A211384Rounding
#print axioms A211384Rounding.orbit_scale_bound
#print axioms A211384Rounding.orbit_scale_step
#print axioms A211384Rounding.orbit_mul_step
