import A211384Reflect19Composite
import A211384Bit19Power
import A211384Dyn19Growth

/-!
# Power growth with exponent 49/20

Use the factorization of every fourfold quotient as two doubling
quotients to replace 28 by 30.  The only new short interval needed is
at the ratio 5/2, where the unconditional tripling estimate on terms
follows from the doubling quotient at a prime.
-/

namespace A211384Reflect19
open A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}


theorem five_halves (hm : 600 ≤ m) (hn : 5*m≤2*n) : 3*a m ≤ a n := by
  rcases le_total m (2^127) with hf|hf
  · have := A211384Dyn19.growth (by omega : 155≤ m) hf (by omega : 20*m≤9*n)
    omega
  exact (A211384Short.raw_double hf (by omega)).le

private theorem initial49_numbers (hy : 0<y) (ha : y≤32 → u≤360)
    (hb : u≤2^40) (hc : 2^63≤v) : 16000^49*u^20 ≤ y^49*v^20 := by
  by_cases h : y≤32
  · exact Nat.le_trans (Nat.mul_le_mul_left (16000^49) (Nat.pow_le_pow_left (ha h) 20))
      (Nat.le_trans (by decide : 16000^49*360^20 ≤ 1^49*(2^63)^20)
        (Nat.mul_le_mul (Nat.pow_le_pow_left hy 49) (Nat.pow_le_pow_left hc 20)))
  exact Nat.le_trans (Nat.mul_le_mul_left (16000^49) (Nat.pow_le_pow_left hb 20))
    (Nat.le_trans (by decide : 16000^49*(2^40)^20 ≤ 32^49*(2^63)^20)
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 32≤y) 49) (Nat.pow_le_pow_left hc 20)))

theorem initial49_range (hy : 0<y) (hu : y≤600) :
    16000^49*a y^20 ≤ y^49*a 16000^20 := by
  refine initial49_numbers hy ?_ ((increasing.monotone (by omega : y≤1000)).trans thousand) base_lower
  intro h
  have hb := increasing.monotone h
  rw [show a 32=360 by rw [←table_eq 32 (by decide) (by decide)];decide +kernel] at hb
  exact hb


private theorem power_start {c t : ℕ} (hn : 6*n≤c*m) (hg : t*a m ≤ a n)
    (ht : c^49≤12^49*t^20) :
    n^49*a m^20≤(2*m)^49*a n^20 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<6^49)
  calc
    _ = (6*n)^49*a m^20 := by rw [mul_pow,mul_assoc]
    _ ≤ (c*m)^49*a m^20 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _)
    _ = (c^49*(m^49*a m^20)) := by rw [mul_pow,mul_assoc]
    _ ≤ (12^49*t^20)*(m^49*a m^20) := Nat.mul_le_mul_right _ ht
    _ = 6^49*((2*m)^49*(t*a m)^20) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg _))

theorem from_49_power (hw : Four) (hm : 600≤ m) (h₀ : m≤n) :
    n^49*a m^20 ≤ (2*m)^49*a n^20 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hr : 4*m≤n
    · let k := n/4
      have hk : m≤k := by unfold k;omega
      have hk' : k<n := by unfold k;omega
      have hk₁ : 4*k≤n := by unfold k;omega
      have hs := composite_four (by omega : 0 < k) (hw k (by omega))
      have h₁ := hs.trans (increasing.monotone hk₁)
      have h₂ := ih k hk' hk
      have h₃ := Nat.pow_le_pow_left (show 1000*n≤4005*k by unfold k;omega) 49
      rw [mul_pow,mul_pow] at h₃
      have h₄ := Nat.mul_le_mul_right (k^49) (by decide : 4005^49 ≤ 1000^49*30^20)
      rw [mul_assoc] at h₄
      have ht : n^49≤30^20*k^49 := Nat.le_of_mul_le_mul_left (h₃.trans h₄) (by positivity)
      calc
        _ ≤ (30^20*k^49)*a m^20 := Nat.mul_le_mul_right _ ht
        _ = 30^20*(k^49*a m^20) := by rw [mul_assoc]
        _ ≤ 30^20*((2*m)^49*a k^20) := Nat.mul_le_mul_left _ h₂
        _ = (2*m)^49*(30*a k)^20 := by rw [mul_pow 30,mul_left_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _)
    by_cases hn : 7*m≤2*n
    · exact power_start (by omega : 6*n≤24*m) (seven_halves hm hn) (by decide)
    by_cases hn' : 3*m≤n
    · exact power_start (by omega : 6*n≤21*m)
        ((A211384Global.triple (by omega : 0< m)).trans (increasing.monotone hn')) (by decide)
    by_cases h₄ : 5*m≤2*n
    · exact power_start (by omega : 6*n≤18*m) (five_halves hm h₄) (by decide)
    by_cases h₅ : 2*m≤n
    · exact power_start (by omega : 6*n≤15*m)
        ((double_le (by omega : 0< m)).trans (increasing.monotone h₅)) (by decide)
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_left (increasing.monotone h₀) _)

theorem from_49_interval (hw : Four) (hy : 0<y) (ho : y≤x)
    (hs : 600≤y ∨ 16000≤x) :
    x^49*a y^20 ≤ (2*y)^49*a x^20 := by
  by_cases h : 600≤y
  · exact from_49_power hw h ho
  have hb := initial49_range hy (by omega)
  have hc := from_49_power hw (by decide : 600≤16000) (by omega : 16000≤x)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<16000^49)
  calc
    _ = x^49*(16000^49*a y^20) := by rw [mul_left_comm]
    _ ≤ x^49*(y^49*a 16000^20) := Nat.mul_le_mul_left _ hb
    _ = y^49*(x^49*a 16000^20) := by rw [mul_left_comm]
    _ ≤ y^49*((2*16000)^49*a x^20) := Nat.mul_le_mul_left _ hc
    _ = _ := by rw [mul_pow,mul_pow 2 y];ring

theorem from_49_bound (hw : Four) (_hx : 0<x) (hy : 0<y) (ho : y≤x)
    (hs : 600≤y ∨ 16000≤x)
    (hxy : p*x=q*y) (h : u*a x=v*a y) :
    q^49*u^20 ≤ (2*p)^49*v^20 := by
  have h₀ := from_49_interval hw hy ho hs
  have h₁ := Nat.mul_le_mul_left (p^49*u^20) h₀
  have h₂ : (q^49*u^20)*(y^49*a y^20) ≤ ((2*p)^49*v^20)*(y^49*a y^20) := by
    calc
      _ = (q*y)^49*(u*a y)^20 := by ring
      _ = (p^49*u^20)*(x^49*a y^20) := by rw [←hxy];ring
      _ ≤ _ := h₁
      _ = (2*p)^49*y^49*(u*a x)^20 := by ring
      _ = _ := by rw [h];ring
  exact Nat.le_of_mul_le_mul_right h₂ (Nat.mul_pos (pow_pos hy 49) (pow_pos (pos _ hy) 20))

theorem from_49_double (hw : Four) (hx : 0<x) (hy : 0<y) (ho : y≤x)
    (hs : 300≤y ∨ 8000≤x)
    (hxy : p*x=q*y) (h : u*a x=v*a y) :
    q^49*(u*mult 2 y)^20 ≤ (2*p)^49*(v*mult 2 x)^20 := by
  apply from_49_bound hw (x:=2*x) (y:=2*y) (by omega) (by omega)
    (by omega) (by omega)
  · rw [mul_left_comm p,mul_left_comm q,hxy]
  rw [mult_eq 2 x,mult_eq 2 y]
  calc
    _ = mult 2 x * mult 2 y * (u*a x) := by ring
    _ = _ := by rw [h];ring

end A211384Reflect19
#print axioms A211384Reflect19.from_49_power
#print axioms A211384Reflect19.from_49_double
