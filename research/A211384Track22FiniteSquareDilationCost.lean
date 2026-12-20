import A211384Track22FiniteSquareDilationLower

/-!
# Estimating the total cost of the dilations in bits
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


private theorem dilation_raw (hu : 1024≤u) (hv : 0<v)
    (hk : k≤u) (hl : l+2≤3*u) (hr : r+1≤u) (ha : A≤v)
    (hb : B≤v) :
    k*(3+6*v+(36*A+4*B)*((l+2)*(r+1)+1))≤v*u^4/2 := by
  have h₀ : 1≤u^2 := Nat.pow_pos (by omega : 0<u)
  have h₁ := Nat.mul_le_mul hl hr
  have h₂ := Nat.mul_le_mul_left (40*v)
    (by linarith : (l+2)*(r+1)+1≤4*u^2)
  have h₃ := Nat.mul_le_mul_right ((l+2)*(r+1)+1) (show 36*A+4*B≤40*v by omega)
  have h₄ := Nat.mul_le_mul_left v h₀
  have h₅ := Nat.mul_le_mul_left k (show
      3+6*v+(36*A+4*B)*((l+2)*(r+1)+1)≤169*v*u^2 by linarith)
  have h₆ := Nat.mul_le_mul_right (169*v*u^2) hk
  have h₇ := Nat.mul_le_mul_left (v*u^3) hu
  apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
  linarith [Nat.zero_le (v*u^3)]

theorem dilation_cost (hh : 10≤H) (hk : k<2^H) (hu : 24*H≤k)
    (hr : Nat.log 2 r<k) (hb : r^(20*H+1)≤2^(k-24*H)) :
    k*(3+6*(2^(4*H))^4*2^(k-20*H)+
        (36*2^(k-4*H)+4*2^(20*H)*r^(20*H+1))*
        ((k+20*H+2)*(Nat.log 2 r+1)+1))≤2^(k-1) := by
  have h₀ : 1024≤2^H := Nat.pow_le_pow_right (by decide : 0<2) hh
  have h₁ : 2^(20*H)*r^(20*H+1)≤2^(k-4*H) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ hb)
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ := dilation_raw h₀ (Nat.pow_pos (by decide : 0<2) (n:=k-4*H)) hk.le
    (by omega : k+20*H+2≤3*2^H) (by omega : Nat.log 2 r+1≤2^H)
    (le_refl _) h₁
  rw [←Nat.pow_mul,←Nat.pow_add,show k-4*H+H*4=k by omega] at h₂
  rw [show 2^k/2=2^(k-1) by
    conv => lhs;lhs;rhs;rw [show k=k-1+1 by omega]
    rw [Nat.pow_succ,Nat.mul_div_cancel _ (by decide)]] at h₂
  rw [Nat.mul_assoc 6,←Nat.pow_mul,←Nat.pow_add,show 4*H*4+(k-20*H)=k-4*H by omega,
    Nat.mul_assoc 4]
  exact h₂

end A211384Rounding
#print axioms A211384Rounding.dilation_cost
