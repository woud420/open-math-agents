import A211384SuperTripleInteriorBlocks

/-!
# Simultaneous falls of several quotients at one greedy step
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Interior

variable {n m u v w i j k K b c : ℕ}

open Finset

variable (s : Finset ℕ)

def Shared (s : Finset ℕ) (d : ℕ) : Prop := ∀ p ∈ s, Q p d < Q p (d-1)

def mass (s : Finset ℕ) (b c : ℕ) :=
  ∑ d ∈ Ioc b c, if ∀ p ∈ s, Q p d < Q p (d-1) then a d - a (d-1) else 0

def value (s : Finset ℕ) (d : ℕ) := ∏ p ∈ s, a (p*d)

theorem value_mono (h : b≤c) : value s b ≤ value s c :=
  prod_le_prod fun p _ => increasing.monotone (Nat.mul_le_mul_left p h)

theorem ordinary (h : ¬ Shared s (d+1)) :
    a (d+1)*value s d ≤ a d*value s (d+1) := by
  unfold Shared at h
  push Not at h
  obtain ⟨p,hp,hh⟩ := h
  rw [Nat.add_sub_cancel] at hh
  have ht := Nat.mul_le_mul_left (a (d+1)*a d) hh
  unfold value
  rw [←Finset.mul_prod_erase s _ hp,←Finset.mul_prod_erase s (fun i => a (i*(d+1))) hp,
    ←mul_assoc, ←mul_assoc]
  apply Nat.mul_le_mul _ (value_mono _ (Nat.le_succ d))
  rw [←mul_Q,←mul_Q]
  convert ht using 1 <;> ring

theorem accumulate (h : b≤c) :
    a c * value s b ≤ (a b + mass s b c)*value s c := by
  induction c,h using Nat.le_induction with
  | base => simp [mass]
  | succ c h ih =>
    have ht : mass s b (c+1) = mass s b c +
        (if ∀ p ∈ s, Q p (c+1) < Q p (c+1-1) then a (c+1) - a (c+1-1) else 0) := by
      unfold mass
      rw [Finset.sum_Ioc_succ_top h]
    rw [ht]
    by_cases hs : Shared s (c+1)
    · unfold Shared at hs
      rw [ite_eq_left hs,Nat.add_sub_cancel,←add_assoc,add_mul]
      have ha := increasing (Nat.lt_succ_self c)
      have hx : a (c+1)*value s b = a c*value s b + (a (c+1)-a c)*value s b := by
        rw [←add_mul,Nat.add_sub_of_le ha.le]
      rw [hx]
      have := value_mono s (Nat.le_succ c)
      nlinarith [Nat.mul_le_mul_left (a b+mass s b c) this,
        Nat.mul_le_mul_left (a (c+1)-a c) (value_mono s (h.trans (Nat.le_succ c)))]
    unfold Shared at hs
    rw [ite_eq_right hs,add_zero]
    by_cases hn : 0 < value s c
    swap
    · have := value_mono s h
      rw [show value s b=0 by omega,mul_zero]
      omega
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      _ = (a (c+1)*value s c)*value s b := by ring
      _ ≤ (a c*value s (c+1))*value s b := Nat.mul_le_mul_right _ (ordinary s hs)
      _ = (a c*value s b)*value s (c+1) := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ ih).trans_eq (by ring)

end Interior

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Interior.ordinary
#print axioms SuperGrowth.Triple.Interior.accumulate
