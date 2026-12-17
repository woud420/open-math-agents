import A211384Reflect19Power49

/-!
# Removing the cutoff for the exponent 49/20

Monotonicity reduces the small range to rectangular boxes. In a box
p ≤ y ≤ q and l ≤ x < u, it suffices to compare (u−1)^49 a(q)^20
with (2p)^49 a(l)^20. Each row lists the lower endpoints l in order,
and the last interval ends at 16000.
-/

namespace A211384Reflect19
open A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}



private def row (p q : ℕ) : ℕ → List ℕ → Bool
  | l,[] => decide (0 < l ∧ l ≤ 2500000 ∧ 15999^49*table5 q^20 ≤ (2*p)^49*table5 l^20)
  | l,u::L => decide (0 < l ∧ l ≤ 2500000 ∧ (u-1)^49*table5 q^20 ≤ (2*p)^49*table5 l^20) &&
      row p q u L

private theorem box {l u : ℕ} (hy : p≤y) (hy' : y≤q) (hq : 0<q) (hq' : q≤2500000)
    (hx : l≤x) (hx' : x≤u)
    (h : 0 < l ∧ l ≤ 2500000 ∧ u^49*table5 q^20 ≤ (2*p)^49*table5 l^20) :
    x^49*a y^20 ≤ (2*y)^49*a x^20 := by
  obtain ⟨hl,hl',hh⟩ := h
  rw [table_eq q hq hq',table_eq l hl hl'] at hh
  exact ((Nat.mul_le_mul (Nat.pow_le_pow_left hx' 49)
    (Nat.pow_le_pow_left (increasing.monotone hy') 20)).trans hh).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hy) 49)
        (Nat.pow_le_pow_left (increasing.monotone hx) 20))

private theorem row_ok {l : ℕ} {L : List ℕ} (hy : p≤y) (hy' : y≤q) (hq : 0<q)
    (hq' : q≤2500000) (hx : l≤x) (hx' : x<16000) (h : row p q l L = true) :
    x^49*a y^20 ≤ (2*y)^49*a x^20 := by
  induction L generalizing l with
  | nil =>
    rw [row,decide_eq_true_eq] at h
    exact box hy hy' hq hq' hx (by omega : x≤15999) h
  | cons u L ih =>
    rw [row,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hu : u≤x
    · exact ih hu h.2
    exact box hy hy' hq hq' hx (by omega : x≤u-1) h.1

private theorem low_small (hx : 70 ≤ x) (hu : x<16000) (hy : 0<y) (hy' : y<4) :
    x^49*a y^20 ≤ (2*y)^49*a x^20 := by
  have h₀ : x^49*a 1^20 ≤ (2*1)^49*a x^20 :=
    row_ok le_rfl le_rfl (by decide) (by decide) hx hu (L:=[74,81,109,166,477,750]) (by decide +kernel)
  have h₁ : a y^20 ≤ y^49*a 1^20 := by
    interval_cases y <;> decide +kernel
  calc
    _ ≤ x^49*(y^49*a 1^20) := Nat.mul_le_mul_left _ h₁
    _ = y^49*(x^49*a 1^20) := by rw [mul_left_comm]
    _ ≤ y^49*((2*1)^49*a x^20) := Nat.mul_le_mul_left _ h₀
    _ = _ := by rw [mul_one,mul_pow 2 y,mul_left_comm,mul_assoc]

private theorem mid_small (hx : 2*y < x) (hu : x<16000) (hy : 4≤y) (hy' : y<600) :
    x^49*a y^20 ≤ (2*y)^49*a x^20 := by
  by_cases h₀ : y ≤ 5
  · exact row_ok hy h₀ (by decide) (by decide) (by omega : 8≤x) hu
      (L:=[12,14,17,21,29,38,54,80,196,1075]) (by decide +kernel)
  by_cases h₁ : y ≤ 6
  · exact row_ok (by omega : 6≤y) h₁ (by decide) (by decide) (by omega : 12≤x) hu
      (L:=[16,25,40,70,160,944]) (by decide +kernel)
  by_cases h₂ : y ≤ 10
  · exact row_ok (by omega : 7≤y) h₂ (by decide) (by decide) (by omega : 14≤x) hu
      (L:=[19,29,43,66,133,532]) (by decide +kernel)
  by_cases h₃ : y ≤ 17
  · exact row_ok (by omega : 11≤y) h₃ (by decide) (by decide) (by omega : 22≤x) hu
      (L:=[34,46,69,130,478]) (by decide +kernel)
  by_cases h₄ : y ≤ 27
  · exact row_ok (by omega : 18≤y) h₄ (by decide) (by decide) (by omega : 36≤x) hu
      (L:=[48,72,156,808]) (by decide +kernel)
  by_cases h₅ : y ≤ 46
  · exact row_ok (by omega : 28≤y) h₅ (by decide) (by decide) (by omega : 56≤x) hu
      (L:=[80,169,744]) (by decide +kernel)
  by_cases h₆ : y ≤ 70
  · exact row_ok (by omega : 47≤y) h₆ (by decide) (by decide) (by omega : 94≤x) hu
      (L:=[160,556]) (by decide +kernel)
  by_cases h₇ : y ≤ 126
  · exact row_ok (by omega : 71≤y) h₇ (by decide) (by decide) (by omega : 142≤x) hu
      (L:=[248,683]) (by decide +kernel)
  by_cases h₈ : y ≤ 216
  · exact row_ok (by omega : 127≤y) h₈ (by decide) (by decide) (by omega : 254≤x) hu
      (L:=[347,861]) (by decide +kernel)
  by_cases h₉ : y ≤ 340
  · exact row_ok (by omega : 217≤y) h₉ (by decide) (by decide) (by omega : 434≤x) hu
      (L:=[996]) (by decide +kernel)
  exact row_ok (by omega : 341≤y) (by omega : y≤599) (by decide) (by decide)
    (by omega : 682≤x) hu (L:=[1262]) (by decide +kernel)

theorem all_49_interval (hw : Four) (hy : 0<y) (ho : y≤x) (hs : 4≤y ∨ 70≤x) :
    x^49*a y^20 ≤ (2*y)^49*a x^20 := by
  by_cases hu : x<16000
  · by_cases h₀ : y<4
    · exact low_small (by omega) hu hy h₀
    by_cases h₁ : 2*y < x
    · by_cases h₂ : y<600
      · exact mid_small h₁ hu (by omega) h₂
      exact from_49_power hw (by omega) ho
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_left (increasing.monotone ho) _)
  exact from_49_interval hw hy ho (by omega)

theorem all_49_bound (hw : Four) (_hx : 0<x) (hy : 0<y) (ho : y≤x)
    (hs : 4≤y ∨ 70≤x)
    (hxy : p*x=q*y) (h : u*a x=v*a y) :
    q^49*u^20 ≤ (2*p)^49*v^20 := by
  have h₀ := all_49_interval hw hy ho hs
  have h₁ := Nat.mul_le_mul_left (p^49*u^20) h₀
  have h₂ : (q^49*u^20)*(y^49*a y^20) ≤ ((2*p)^49*v^20)*(y^49*a y^20) := by
    calc
      _ = (q*y)^49*(u*a y)^20 := by ring
      _ = (p^49*u^20)*(x^49*a y^20) := by rw [←hxy];ring
      _ ≤ _ := h₁
      _ = (2*p)^49*y^49*(u*a x)^20 := by ring
      _ = _ := by rw [h];ring
  exact Nat.le_of_mul_le_mul_right h₂ (Nat.mul_pos (pow_pos hy 49) (pow_pos (pos _ hy) 20))

theorem all_49_double (hw : Four) (hx : 0<x) (hy : 0<y) (ho : y≤x)
    (hs : 2≤y ∨ 35≤x)
    (hxy : p*x=q*y) (h : u*a x=v*a y) :
    q^49*(u*mult 2 y)^20 ≤ (2*p)^49*(v*mult 2 x)^20 := by
  apply all_49_bound hw (x:=2*x) (y:=2*y) (by omega) (by omega)
    (by omega) (by omega)
  · rw [mul_left_comm p,mul_left_comm q,hxy]
  rw [mult_eq 2 x,mult_eq 2 y]
  calc
    _ = mult 2 x * mult 2 y * (u*a x) := by ring
    _ = _ := by rw [h];ring

end A211384Reflect19
#print axioms A211384Reflect19.all_49_interval
#print axioms A211384Reflect19.all_49_double
