import A211384Track22FiniteSquareBinaryInterval

/-!
# Approximating an integral product by a power of two times a grid point

For fixed m, choose the extremal i for a(iz)/i^s on D≤ i≤6D.
Approximate m·i on each side by 2^t j where j is in the same grid.
-/
namespace A211384Rounding

variable {D i j t m M k B : ℕ}

theorem binary_grid_bracket (hD : 1≤D) (hm : 2≤m) (hM : m≤M)
    (hi : D≤ i) (hh : i≤6*D) :
    ∃ t l u : ℕ, D≤l ∧ l≤6*D ∧ D≤u ∧ u≤6*D ∧
      2^t*l<m*i ∧ m*i<2^t*u ∧ 2^t*u≤12*M*D ∧
      2^t*u*D≤m*i*D+m*i ∧ m*i*D≤2^t*l*D+m*i := by
  let N := m*i/(2*D)
  have h₀ : 1≤N := (Nat.le_div_iff_mul_le (by omega)).mpr
    (by rw [Nat.one_mul];exact Nat.mul_le_mul hm hi)
  let t := Nat.log 2 N
  let T := 2^t
  have ht : 0<T := Nat.pow_pos (by decide)
  have h₁ : T*(2*D)≤m*i :=
    (Nat.le_div_iff_mul_le (by omega)).mp (Nat.pow_log_le_self _ (by omega : N≠0))
  have h₂ : m*i<T*2*(2*D) := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mp
    rw [show T*2=2^(Nat.log 2 N).succ from (Nat.pow_succ ..).symm]
    exact Nat.lt_pow_succ_log_self (by decide) N
  have h₂ : m*i<T*(6*D) := Nat.lt_of_lt_of_le h₂ (by
    rw [show T*2*(2*D)=T*(4*D) by ring]
    exact Nat.mul_le_mul_left _ (by omega))
  let l := (m*i-1)/T
  let u := m*i/T+1
  have h₄ : T*l≤m*i-1 := Nat.mul_div_le _ _
  have h₅ : m*i-1<T*(l+1) := Nat.lt_mul_div_succ _ ht
  have h₆ : T*(m*i/T)≤m*i := Nat.mul_div_le _ _
  have h₇ : m*i<T*u := Nat.lt_mul_div_succ _ ht
  have h₈ : T*(m*i/T+1)≤m*i+T := by rw [Nat.mul_add,Nat.mul_one];omega
  have h₉ : T*u≤m*i+T := h₈
  have h₁₀ : m*i≤T*l+T := by rw [Nat.mul_add,Nat.mul_one] at h₅;omega
  have h₁₁ : T*D≤m*i-1 := by
    have h₁₂ := Nat.mul_pos ht (by omega : 0<D)
    rw [Nat.mul_left_comm T 2] at h₁
    omega
  have hl : D≤l := (Nat.le_div_iff_mul_le ht).mpr (by rw [Nat.mul_comm];exact h₁₁)
  have hu : u≤6*D := Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul ht).mpr
    (by rw [Nat.mul_comm (6*D) T];exact h₂))
  have h₁₂ : l<u := Nat.lt_of_mul_lt_mul_left (by omega : T*l<T*u)
  have hm' : m*i≤M*(6*D) := Nat.mul_le_mul hM hh
  have h₁₃ := Nat.le_mul_of_pos_right T (by omega : 0<2*D)
  have h₁₄ : T*D≤m*i := by omega
  refine ⟨t,l,u,hl,by omega,by omega,hu,by change T*l<m*i;omega,h₇,?_,?_,?_⟩
  · change T*u≤_
    rw [show 12*M*D=2*(M*(6*D)) by ring]
    omega
  · have := Nat.mul_le_mul_right D h₉
    rw [Nat.add_mul] at this
    change T*u*D≤_
    omega
  · have := Nat.mul_le_mul_right D h₁₀
    rw [Nat.add_mul] at this
    change _≤T*l*D+_
    omega

end A211384Rounding
#print axioms A211384Rounding.binary_grid_bracket
