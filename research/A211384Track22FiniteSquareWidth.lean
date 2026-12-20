import A211384Track22FiniteSquareFlatExclude
import A211384Track22FiniteRatioCube

/-!
# Widths X(1+rY) at an exact power

Here X=a(p), Y=X−1. When the two doubling quotients both equal u,
a(p²)=X^m at a unit step gives uY ∣ X^m−1. A final width
X(1+rY) gives u ∣ Y(1+rX). The binomial formula and reduction
modulo u therefore yield u ∣ m(r^m−(−1)^m).
-/
namespace A211384Rounding

variable {p j k n m x y z b e u r : Nat}

open private flat_binomial from A211384Track22FiniteSquareFlatExclude

private theorem width_multiple (hy : 0<y) (hu : u∣y*z) (hb : u*y∣b)
    (hh : (y+1)^m=b+1) : u∣m*z := by
  have h₁ := (flat_binomial y m).mul_right' z
  rw [hh,Nat.add_comm b,Nat.add_mul,Nat.add_mul,show y*y*z=y*z*y by ac_rfl] at h₁
  have h₂ := h₁.of_dvd (Nat.mul_dvd_mul_right hu y)
  have h₃ := Nat.ModEq.add_left_cancel (Nat.ModEq.refl (1*z)) h₂
  have h₄ := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right_of_dvd hb z)
  apply Nat.dvd_of_mul_dvd_mul_right hy
  rw [show m*z*y=m*y*z by ac_rfl]
  exact Nat.modEq_zero_iff_dvd.mp (h₃.symm.trans h₄)

private theorem width_shift (ht : u∣m*(1+r*x)) (i : Nat) :
    (m:ℤ)*((r:ℤ)*x)^i ≡ (m:ℤ)*(-1)^i [ZMOD (u:ℤ)] := by
  have h₁ : (m:ℤ)*(1+(r:ℤ)*x) ≡ 0 [ZMOD (u:ℤ)] := by
    have h₂ := Int.natCast_modEq_iff.mpr (Nat.modEq_zero_iff_dvd.mpr ht)
    push_cast at h₂
    exact h₂
  have h₂ := h₁.sub_right (m:ℤ)
  rw [mul_add,mul_one,add_sub_cancel_left,zero_sub] at h₂
  induction i with
  | zero => rw [pow_zero,pow_zero]
  | succ i ih =>
    rw [pow_succ,pow_succ,←mul_assoc,←mul_assoc (m:ℤ)]
    apply Int.ModEq.trans (ih.mul_right _)
    rw [mul_right_comm (m:ℤ),mul_right_comm (m:ℤ) ((-1)^i),mul_neg_one]
    exact h₂.mul_right _

theorem square_width_divides (hy : 0<y) (hx : x=y+1)
    (hu : u∣y*(1+r*x)) (hb : u*y∣b) (hh : x^m=b+1) :
    (u:ℤ)∣(m:ℤ)*((r:ℤ)^m-(-1)^m) := by
  have ht := width_multiple hy hu hb (by rw [←hx];exact hh : (y+1)^m=b+1)
  have h₁ : x^m ≡ 1 [MOD u] := by
    rw [hh]
    have h₂ := Nat.dvd_trans (Nat.dvd_mul_right u y) hb
    simpa using (Nat.modEq_zero_iff_dvd.mpr h₂).add_right 1
  have h₂ := Int.natCast_modEq_iff.mpr h₁
  push_cast at h₂
  have h₃ := width_shift ht m
  rw [mul_pow] at h₃
  have h₄ := (h₂.mul_left ((r:ℤ)^m)).mul_left (m:ℤ)
  rw [mul_one] at h₄
  rw [mul_sub]
  exact Int.modEq_iff_dvd.mp (h₃.symm.trans h₄)

theorem square_width_cost (hy : 0<y) (hx : x=y+1)
    (hu : u∣y*(1+r*x)) (hb : u*y∣b) (hh : x^m=b+1)
    (hm : 0<m) (hr : r≠1 ∨ ¬Even m) :
    u≤(2*(r+1))^m := by
  have h₁ := square_width_divides hy hx hu hb hh
  let t := (r:ℤ)^m-(-1)^m
  have h₂ : u∣m*t.natAbs := by
    have h₃ := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h₁)
    rw [Int.natAbs_mul,Int.natAbs_natCast] at h₃
    exact h₃
  have h₃ : 0<t.natAbs := by
    apply Int.natAbs_pos.mpr
    intro hh'
    have ht : (r:ℤ)^m=(-1)^m := sub_eq_zero.mp hh'
    have hr' : r=1 := by
      have hi := congrArg Int.natAbs ht
      rw [Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,
        Int.natAbs_natCast,one_pow] at hi
      by_contra! h
      by_cases hz : r=0
      · rw [hz,Nat.zero_pow hm] at hi
        omega
      have := Nat.one_lt_pow (by omega : m≠0) (by omega : 1<r)
      omega
    have ho := Nat.not_even_iff_odd.mp (hr.resolve_left (not_not.mpr hr'))
    rw [hr',Nat.cast_one,one_pow,ho.neg_one_pow] at ht
    omega
  have h₄ := Int.natAbs_sub_le ((r:ℤ)^m) ((-1)^m)
  rw [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,one_pow] at h₄
  have h₅ := Nat.pow_lt_pow_left ((by omega : r<r+1)) (by omega : m≠0)
  have h₆ := Nat.le_of_dvd (Nat.mul_pos hm h₃) h₂
  rw [Nat.mul_pow]
  exact Nat.le_trans h₆ (Nat.mul_le_mul Nat.lt_two_pow_self.le (by unfold t;omega))

end A211384Rounding
#print axioms A211384Rounding.square_width_divides
#print axioms A211384Rounding.square_width_cost
