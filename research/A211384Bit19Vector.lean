import A211384ShortTerms

/-!
# Packed rows of seventeen 40-bit counters

Each word stores one counter for each odd residue modulo 32 and one
for the even residues. A run of identical words is a geometric sum.
-/
namespace A211384Bit19
open A211384Short
set_option maxHeartbeats 4500000
set_option maxRecDepth 48000

def base : Nat := 1099511627776
def word : Nat := 2^680
def rep : Nat := (word-1)/(base-1)
def pad (k : Nat) := ((1 <<< (680*k))-1)/(word-1)
structure Row where
  d : Nat
  plus : Nat
  minus : Nat
  cap : Nat
  cells : Nat

def Row.get (r : Row) (n : ℕ) :=
  (r.cells >>> (680*((n+1)%32/2))) &&& (word-1)

def get (r : Row) (n : Nat) :=
  r.get n +
    (if point n = 1 then r.plus else r.minus)*rep
def span (r : Row) (n k fuel : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | i+1 =>
    let j := n/r.d
    let u := r.d-n%r.d
    let x := get r j
    if k≤u then x*pad k else
      x*pad u + (span r (n+u) (k-u) i <<< (680*u))
def vec (n k : Nat) : List Row → Nat
  | [] => 0
  | r::rs => span r n k k + vec n k rs

def ok (L : List Row) (shift n k c : ℕ) : Bool :=
  let p := rep*pad k
  ((vec n k L + (549755813887-shift-c)*p) &&& (549755813888*p)) == 0

end A211384Bit19
