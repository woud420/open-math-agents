import A211384Pairs

/-!
# A second pass over the greedy sequence

The input table ends at 125000. Only its entries at proper divisors
are needed to certify 125001 through 250000. A possible prime 2n+1 is
sieved by 500! as a necessary condition only. This pass includes all
half-indices, including composite ones.
-/

namespace A211384Stream
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Certificate (prime modulus)

def passes (n x : ℕ) : Bool :=
  n ≤ 125000 || n%6 != 5 || !prime (2*n+1) || x%2 == 0 || A211384Stride.run x 160 30

def valid (hint f : ℕ → ℕ) (n : ℕ) : Bool :=
  let t := modulus hint f n 17 n
  t != 0 && f n == (f (n-1)/t+1)*t && (f n != f (n-1)+1 || t == 1) &&
    passes n (f n)

def block (hint f : ℕ → ℕ) (start : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => block hint f start i && valid hint f (start+i+1)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- From 125001 onward every proper divisor lies in the verified prefix.
A zero accumulator is absorbing and signals a failed check. -/
def advance (hint f : ℕ → ℕ) (start seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | i+1 =>
    let v := advance hint f start seed i
    let t := modulus hint f (start+i+1) 17 (start+i+1)
    let u := (v/t+1)*t
    if v != 0 && t != 0 && (u != v+1 || t == 1) && passes (start+i+1) u then u else 0

def verified (hint f seed : ℕ → ℕ) (i : ℕ) : Bool :=
  let t := advance hint f (125000+500*i) (seed i) 500
  t != 0 && t == seed (i+1)

def sequence (hint f seed : ℕ → ℕ) (start : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => sequence hint f seed start i && verified hint f seed (start+i)

end A211384Stream
