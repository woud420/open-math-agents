import A211384SuperTripleRelative

/-!
# Prime powers which survive cancellation

The reduced denominator of the triple ratio divides the product of
three earlier gcds. At least one component still shares a large prime
power with that denominator, even after cancellation by the full numerator.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
namespace Uniform
namespace Sampling
variable {X Y W L : ℕ}

def largePrimePower (L X : ℕ) := ∃ p k : ℕ, p.Prime ∧ L < p^k ∧ p^k ∣ X

theorem large_factor (h : L.factorial < X) : largePrimePower L X := by
  unfold largePrimePower
  by_contra! hh
  apply h.not_ge
  apply Nat.le_of_dvd (Nat.factorial_pos L)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  apply Nat.dvd_factorial (pow_pos hp.pos _)
  exact le_of_not_gt fun h' => hh p k hp h' hk

def denom (X Y : ℕ) := X/X.gcd Y

theorem denom_dvd (X Y : ℕ) : denom X Y ∣ X :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)

theorem lt_denom (hy : 0<Y) (h : B*Y<X) : B < denom X Y := by
  apply Nat.lt_of_mul_lt_mul_right (a:=X.gcd Y)
  rw [denom,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
  exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd hy (Nat.gcd_dvd_right ..))).trans_lt h

theorem distribute (h : W ∣ X*Y) : W ∣ W.gcd X * W.gcd Y := by
  obtain ⟨i,j,hi,hj,rfl⟩ := Nat.dvd_mul.mp h
  exact Nat.mul_dvd_mul (Nat.dvd_gcd (dvd_mul_right ..) hi)
    (Nat.dvd_gcd (dvd_mul_left ..) hj)

theorem distribute_three (h : W ∣ X*Y*z) : W ∣ W.gcd X * W.gcd Y * W.gcd z := by
  have hx : (W.gcd (X*Y)).gcd X ∣ W.gcd X :=
    Nat.gcd_dvd_gcd_of_dvd_left X (Nat.gcd_dvd_left ..)
  have hy : (W.gcd (X*Y)).gcd Y ∣ W.gcd Y :=
    Nat.gcd_dvd_gcd_of_dvd_left Y (Nat.gcd_dvd_left ..)
  exact (distribute h).trans (Nat.mul_dvd_mul_right
    ((distribute (Nat.gcd_dvd_right ..)).trans (Nat.mul_dvd_mul hx hy)) _)

def squareDenom (d : ℕ) := denom (Q 3 d) (Q 3 (3*d))
def tripleDenom (x y : ℕ) := denom (deficit x y) (3*(Q 2 (x*y)/joint x y))

theorem square_large (hd : 0<d) (h : Loss 3 3 B d) : B < squareDenom d :=
  lt_denom (qpos (by decide) (Nat.mul_pos (by decide) hd)) h

theorem triple_large (hx : 0<x) (hy : 0<y) (h : ¬Balanced 2 x y B) :
    B < tripleDenom x y := by
  apply lt_denom (Nat.mul_pos (by decide) (quotient_pos hx hy))
  rw [←mul_assoc,mul_comm B 3]
  exact (small_balance hx hy).mp h

inductive Kind where
  | first
  | second
  | common

def component (i : Kind) (x y : ℕ) := match i with
  | .first => shared x y
  | .second => shared y x
  | .common => both x y

def residual (i : Kind) (x y : ℕ) := (tripleDenom x y).gcd (component i x y)

theorem split_component (h : B < tripleDenom x y) :
    ∃ i, B < residual i x y ^ 3 := by
  let D := tripleDenom x y
  let X := residual .first x y
  let Y := residual .second x y
  let Z := residual .common x y
  have hd : 0<D := Nat.zero_lt_of_lt h
  have hm : D ∣ X * Y * Z := distribute_three (X:=shared x y) (Y:=shared y x)
    (z:=both x y) (denom_dvd ..)
  have hp : D ≤ X * Y * Z := Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hd)
      (Nat.gcd_pos_of_pos_left _ hd)) (Nat.gcd_pos_of_pos_left _ hd)) hm
  let A := max (max X Y) Z
  have hx' : X ≤ A := (le_max_left ..).trans (le_max_left ..)
  have hy' : Y ≤ A := (le_max_right ..).trans (le_max_left ..)
  have hz' : Z ≤ A := le_max_right ..
  have ht : B < A^3 := (h.trans_le hp).trans_le
    ((Nat.mul_le_mul (Nat.mul_le_mul hx' hy') hz').trans_eq (by ring))
  unfold A at ht
  rcases max_choice (max X Y) Z with h₁|h₁
  · rw [h₁] at ht
    rcases max_choice X Y with h₂|h₂
    · rw [h₂] at ht
      exact ⟨.first,ht⟩
    rw [h₂] at ht
    exact ⟨.second,ht⟩
  rw [h₁] at ht
  exact ⟨.common,ht⟩

structure LargeAt (i : Kind) (x y B L : ℕ) : Prop where
  loss : ¬Balanced 2 x y B
  greedy : 3*B*(a (2*x*y)/M (2*x*y)) < deficit x y
  size : B < tripleDenom x y
  cube : B < residual i x y ^ 3
  large : largePrimePower L (residual i x y)

theorem component_large (hx : 1<x) (hy : 1<y) (hL : L.factorial^3≤B)
    (h : ¬Balanced 2 x y B) : ∃ i, LargeAt i x y B L := by
  have h₀ := triple_large (by omega : 0<x) (by omega : 0<y) h
  obtain ⟨i,hi⟩ := split_component h₀
  refine ⟨i,h,multiplier_lt hx hy h,h₀,hi,large_factor ?_⟩
  exact lt_of_not_ge fun hh => hi.not_ge ((Nat.pow_le_pow_left hh 3).trans hL)

end Sampling
end Uniform
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Sampling.square_large
#print axioms SuperGrowth.Triple.Uniform.Sampling.component_large
