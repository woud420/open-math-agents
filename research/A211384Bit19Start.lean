import A211384Bit19Batch
import A211384Bit19Row

/-!
# Initial interval and the first two cutoffs
-/
namespace A211384Bit19
open A211384Short
set_option maxHeartbeats 800000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 1024

def allows (n j : ℕ) : ℕ := if n=3 ∧ (j=5 ∨ j=16) then 100000000 else 0

def tailCost (n : ℕ) : ℕ :=
  (if 5550≤n then 189600000 else 0) +
  (if 5610≤n then 224900000 else 0) +
  (if 38400≤n then 461000000 else 0) +
  (if 41472≤n then 221600000 else 0) +
  (if 57984≤n then 152100000 else 0) +
  (if 112128≤n then 375500000 else 0) +
  (if 1090176≤n then 364000000 else 0) +
  (if 2304000≤n then 20853000000 else 0)

theorem start : ∀ n : Fin 4, ∀ j : Fin 17,
    pick (pack n.val data) j.val ≤ shift + allows n.val j.val := by decide +kernel

theorem pre : ∀ i : Fin 47, ok data shift (4+i.val*118) 118 0 := by decide +kernel
theorem first : ok data shift 5550 60 189600000 := by decide +kernel
theorem second : ok data shift 5610 150 414500000 := by decide +kernel

end A211384Bit19
#print axioms A211384Bit19.pre
