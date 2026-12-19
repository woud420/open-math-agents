import A211384Track22EndEither
import A211384Track22StepTie

/-!
# Interpolating two powers at opposite sides of a jump
-/
namespace A211384Rounding

variable {r s x i m d : Nat}

theorem interp_odd_fit (hr : IsPrime r) (hs : IsPrime s) (ho : 3≤r)
    (hl : 2*r≤s) (hx : r≤x) :
    ∃ i m, 0<i ∧ r*i<s ∧ ¬2∣m ∧ r≤m ∧ m*i≥s ∧
      m*(m-1)<(2*r-m)*(s*x) := by
  let i := s/r
  have ht : r<s := by omega
  have hd : ¬r∣s := fun h=>by have := hs.factors r h;omega
  have hi : r*i<s := by
    have := Nat.mul_div_le s r
    apply Nat.lt_of_le_of_ne this
    exact fun he=>hd ⟨i,he.symm⟩
  have hu : s<r*i+r := by
    have := Nat.div_add_mod s r
    have := Nat.mod_lt s (by omega : 0<r)
    unfold i
    omega
  have hy : 0<i := Nat.div_pos (by omega) (by omega)
  have hv : 2≤i := (Nat.le_div_iff_mul_le (by omega : 0<r)).mpr (by omega)
  by_cases he : r=3
  · subst r
    have hs' := odd_prime_not_even hs (by omega)
    have hh := Nat.mul_le_mul (by omega : 7≤s) hx
    refine ⟨i,5,hy,hi,by decide,by decide,by omega,?_⟩
    omega
  have hh := odd_prime_not_even hr ho
  have hg : 5≤r := by omega
  refine ⟨i,2*r-3,hy,hi,by omega,by omega,?_,?_⟩
  · rw [Nat.sub_mul,Nat.mul_assoc]
    have ht := Nat.mul_le_mul_left (r-3) hv
    rw [Nat.mul_comm _ 2,Nat.sub_mul] at ht
    omega
  have h₁ := Nat.mul_le_mul (by omega : 2*r≤s) hx
  have h₂ := Nat.mul_le_mul (by omega : 2*r-3≤2*r) (by omega : 2*r-3-1≤2*r)
  rw [Nat.mul_assoc] at h₁
  rw [Nat.mul_mul_mul_comm] at h₂
  have := Nat.mul_pos (by omega : 0<s) (by omega : 0<x)
  rw [show 2*r-(2*r-3)=3 by omega]
  omega

end A211384Rounding
#print axioms A211384Rounding.interp_odd_fit
