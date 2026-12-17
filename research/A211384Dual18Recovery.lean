import A211384Dual18Power
import A211384TripleExactProduct

/-!
# Applying the exponent 13/5 to both recovered factors

The same power estimate holds down to a base of one once the
target index exceeds 1664100. For a deletion m=d/p we can start
at either m or 2m without leaving the controlled interval.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}

variable {z c : ℕ}

private theorem abstract_power {b w : ℕ} (hm : 0< m) (hb : b≤x)
    (hx : 2^128*x^3≤y) (h₁ : n^13*y^5≤(2*1664100)^13*w^5) :
    n^13*b^5 ≤ (2*m)^13*w^5 := by
  have h₂ : (2*1664100)^13 ≤ (2^128:ℕ)^5 := by decide
  have h₃ : b≤x^3 := hb.trans (Nat.le_self_pow (by decide : (3:ℕ)≠0) _)
  have h₄ := (Nat.mul_le_mul_left (2^128) h₃).trans hx
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0<(2*1664100)^13)
  calc
    _ = n^13*((2*1664100)^13*b^5) := by rw [mul_left_comm]
    _ ≤ n^13*((2^128)^5*b^5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₂)
    _ ≤ n^13*y^5 := Nat.mul_le_mul_left _ (by rw [←mul_pow];exact Nat.pow_le_pow_left h₄ _)
    _ ≤ _ := h₁.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity)))

theorem power_any (hl : FirstLow d) (hm : 0< m) (h₀ : m≤n)
    (hn : 1664100≤n) (hu : n≤2*d) :
    n^13*a m^5 ≤ (2*m)^13*a n^5 := by
  by_cases hx : 600≤ m
  · exact first_power hl hx h₀ hu
  exact abstract_power (x:=a 48000) (y:=a 1664100) hm
    (increasing.monotone (by omega)) A211384GrowthTriple.high_ratio
    (first_power hl (by decide) hn hu)

theorem power_target (hl : FirstLow (p*m)) (_hp : 0<p)
    (hx : 0<x) (hy : 2*(p*m)=x*y) : x^13 ≤ 2^13*mult x y^5 := by
  have hd := hl.large
  have hy' : 0<y := Nat.pos_of_mul_pos_left (show 0<x*y by omega)
  have h := power_any (m:=y) (n:=x*y) hl hy' (Nat.le_mul_of_pos_left y hx) (by omega : 1664100≤x*y)
    hy.ge
  rw [mult_eq x y,mul_pow x y,mul_pow 2,mul_pow (mult x y)] at h
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (pow_pos hy' 13) (pow_pos (pos _ hy') 5))
  rw [mul_assoc (2^13),mul_left_comm (mult x y ^ 5),←mul_assoc (x^13),←mul_assoc (2^13) (y^13)]
  exact h

theorem power_two_targets (hl : FirstLow (p*m)) (hp : 0<p) :
    p^13 ≤ (mult 2 (p*m)*mult p m)^5 ∧
    p^13*(mult 2 m)^5 ≤ 2^13*(mult 2 (p*m)*mult p m)^5 := by
  have hn := hl.large
  have hm : 0< m := Nat.pos_of_mul_pos_left (by omega : 0<p*m)
  have hx : mult (2*p) m=mult 2 (p*m)*mult p m := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hm)
    rw [←mult_eq,mul_assoc,mul_assoc,←mult_eq,←mult_eq]
  have hy : mult p (2*m)*mult 2 m=mult (2*p) m := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hm)
    rw [mul_assoc,←mult_eq,←mult_eq,←mult_eq,mul_left_comm,mul_assoc]
  have h₁ := power_target hl hp (by omega : 0<2*p) (by rw [mul_assoc] : 2*(p*m)=2*p*m)
  have h₂ := power_target hl hp hp (by rw [mul_left_comm] : 2*(p*m)=p*(2*m))
  rw [mul_pow,hx] at h₁
  have h₃ := Nat.mul_le_mul_right ((mult 2 m)^5) h₂
  rw [mul_assoc (2^13),←mul_pow,hy,hx] at h₃
  exact ⟨Nat.le_of_mul_le_mul_left h₁ (by decide),h₃⟩

end A211384Dual18
#print axioms A211384Dual18.power_two_targets
