import A211384Track22FiniteSquareBinaryCost
import A211384Track22Dyadic

/-!
# Explicit bit length of the binary record cutoff
-/
namespace A211384Rounding

variable {k t m M r u v w n x y : ℕ}

private theorem height_mul (h₁ : x≤2^u) (h₂ : y≤2^v) : x*y≤2^(u+v) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul h₁ h₂

private theorem height_add (h₁ : x≤2^u) (h₂ : y≤2^u) : x+y≤2^(u+1) := by
  rw [Nat.pow_succ]
  omega

private theorem height_pow (h : x≤2^u) (v : ℕ) : x^v≤2^(u*v) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left h _

private theorem height_raise (h : x≤2^u) (h₁ : u≤v) : x≤2^v :=
  Nat.le_trans h (Nat.pow_le_pow_right (by decide) h₁)

private theorem grid_height (hk : 1≤k) (ht : 1≤t) (hh : k≤2^t) :
    gridSize k (gridDepth k) ≤ 2^(48*(k*t)) := by
  let M := gridDepth k
  have h₀ := Nat.le_mul_of_pos_left t hk
  have h₁ := Nat.le_mul_of_pos_right k ht
  have h₂ : M+1≤2^(6+2*t) := by
    have hx := height_mul (by decide : 64≤2^6) (height_pow hh 2)
    unfold M gridDepth
    rw [Nat.mul_comm t 2] at hx
    exact Nat.le_trans (by nlinarith) hx
  have h₃ := height_mul (height_mul (height_mul (height_mul
    (by decide : 8≤2^3) (le_refl (2^(2*k)))) hh)
    (height_pow h₂ k)) (height_pow h₂ k)
  have h₄ : M≤2^(6+2*t) := by omega
  have h₅ := height_mul (height_mul (by decide : 12≤2^4) h₄) (height_mul h₃ h₄)
  exact height_raise h₅ (by nlinarith)

theorem binaryGridFactor_height (hk : 1≤k) (ht : 1≤t) (hh : k≤2^t)
    (hr : r≤2^k) : binaryGridFactor r k≤2^(512*(k*t)) := by
  have h₀ := Nat.le_mul_of_pos_left t hk
  have h₁ := Nat.le_mul_of_pos_right k ht
  have h₂ := height_mul (by decide : 576≤2^10) (height_pow (grid_height hk ht hh) 5)
  have h₃ : gridCost k≤2^(250*(k*t)) := height_raise h₂ (by omega)
  have h₄ := height_mul hr hr
  have h₅ := height_add h₄ (Nat.one_le_pow _ _ (by decide))
  have h₆ := height_mul (by decide : 4≤2^2) h₅
  have h₇ := height_add h₆ (Nat.one_le_pow _ _ (by decide))
  have h₈ := height_mul (by decide : 576≤2^10) (height_pow h₇ 5)
  have h₉ : binaryGridSize r k≤2^(250*(k*t)+1) :=
    height_add (height_raise h₈ (by omega)) h₃
  have h₁₀ := height_mul h₉ h₄
  have h₁₁ := height_add h₁₀ (Nat.one_le_pow _ _ (by decide))
  have h₁₂ := height_mul (height_mul (by decide : 2≤2^1) h₁₁) h₉
  exact height_raise h₁₂ (by omega)

end A211384Rounding
#print axioms A211384Rounding.binaryGridFactor_height
