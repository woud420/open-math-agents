import A211384Bit19Digit

/-!
# Packed coefficients indexed by the odd classes modulo thirty-two
-/
noncomputable section
namespace A211384Bit19
open A211384Short
set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option exponentiation.threshold 1024

open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
abbrev pick := read base

def offset : ℕ := 400000000

def col (r : ℕ) : ℕ := if r%2=0 then 16 else r%32/2

theorem col_le (i : ℕ) : col i < 17 := by unfold col;split <;> omega
theorem col_mod (i : ℕ) : col (i%32) = col i := by
  unfold col
  split_ifs <;> omega

theorem pick_add {x y : ℕ} (h : ∀ j, j < 17 → pick x j + pick y j < base) :
    ∀ j, j<17 → pick (x+y) j = pick x j + pick y j := read_add h

def Row.item (r : Row) (n : ℕ) := A211384Bit19.get r (n/r.d)
def Row.entry (r : Row) (n i : ℕ) := pick (r.get n) (col i)
def pack (n : ℕ) : List Row → ℕ
  | [] => 0
  | r::rs => r.item n + pack n rs

variable {x j : ℕ}

def copies : ℕ → ℕ
  | 0 => 0
  | k+1 => 1 + base * copies k

theorem pick_rep (hx : x<base) (hj : j<17) : pick (x*rep) j = x := by
  rw [show rep=copies 17 by decide]
  suffices ∀ k, j<k → pick (x*copies k) j=x from this 17 hj
  clear hj
  intro k
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      intro _
      rw [copies,mul_add,mul_one,mul_left_comm,pick,read,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      intro hj'
      rw [copies,mul_add,mul_one,mul_left_comm,pick,read,Nat.add_mul_div_left _ _ (by decide : 0<base),
        Nat.div_eq_of_lt hx,zero_add]
      exact ih k (by omega)

def Good (r : Row) : Prop :=
  0<r.d ∧ r.plus ≤ offset ∧ r.minus ≤ offset ∧ r.cap ≤ offset ∧
  (∀ n : Fin 480, get r n.val < word) ∧
  ∀ i : Fin 32, r.entry 0 i.val = offset ∧
    ∀ n : Fin 32, r.entry n.val i.val + r.plus ≤ offset + r.cap ∧
      r.entry (n.val+1) i.val + offset = r.entry n.val i.val +
        r.entry 1 ((n.val+1)*i.val)

instance (r : Row) : Decidable (Good r) := by unfold Good;infer_instance

def clean : List Row → Bool
  | [] => true
  | r::rs => decide (Good r) && clean rs

def totalCap : List Row → ℕ
  | [] => 0
  | r::rs => r.cap + totalCap rs

def bias : List Row → ℕ
  | [] => 0
  | r::rs => offset + r.minus + bias rs

theorem entry_mod (r : Row) (n i : ℕ) : r.entry (n%32) (i%32) = r.entry n i := by
  rw [Row.entry,Row.entry,col_mod]
  unfold Row.get
  rw [show (n%32+1)%32=(n+1)%32 by omega]

theorem Good.zero (h : Good r) (i : ℕ) : r.entry 0 i=offset := by
  rw [←entry_mod]
  exact (h.2.2.2.2.2 ⟨i%32,by omega⟩).1

theorem Good.bound (h : Good r) (n i : ℕ) :
    r.entry n i+r.plus ≤ offset+r.cap := by
  rw [←entry_mod]
  exact ((h.2.2.2.2.2 ⟨i%32,by omega⟩).2 ⟨n%32,by omega⟩).1

theorem Good.step (h : Good r) (n i : ℕ) :
    r.entry (n+1) i + offset = r.entry n i + r.entry 1 ((n+1)*i) := by
  have e := ((h.2.2.2.2.2 ⟨i%32,by omega⟩).2 ⟨n%32,by omega⟩).2
  change r.entry (n%32+1) (i%32) + offset = r.entry (n%32) (i%32) +
    r.entry 1 ((n%32+1)*(i%32)) at e
  rw [entry_mod,←entry_mod r (n%32+1),Nat.mod_mod,
    show (n%32+1)%32=(n+1)%32 by omega,entry_mod,←entry_mod r 1,Nat.mul_mod,
    show (n%32+1)%32=(n+1)%32 by omega,Nat.mod_mod,←Nat.mul_mod,entry_mod] at e
  exact e

end A211384Bit19
#print axioms A211384Bit19.Good.step
