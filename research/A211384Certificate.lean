import A211384Stride

/-!
# Checking a long block of the greedy sequence using prime cofactors

A factor hint is only a proposed divisor. Each step checks divisibility
and primality, and the last factor is checked independently. For a prime
q dividing n the lcm needs the term at n/q. Every proper divisor of n
divides at least one of these cofactors.
-/

namespace A211384Certificate
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

def prime (n : ℕ) : Bool :=
  if 500 < n then Nat.gcd n (Nat.factorial 500) == 1
  else 1 < n && Nat.gcd n (Nat.factorial (n-1)) == 1

/-- Zero denotes a rejected certificate. A zero hint claims that the
remaining cofactor is prime. -/
def modulus (hint f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, m =>
    let q := hint m
    if q == 0 then
      if prime m then f (n/m) else 0
    else if prime q && m%q == 0 then
      Nat.lcm (f (n/q)) (modulus hint f n i (m/q))
    else 0

/-- Only the indicated residue class and prime pairs need the order check. -/
def passes (n x : ℕ) : Bool :=
  n%6 != 5 || !prime n || !prime (2*n+1) || x%2 == 0 || A211384Stride.run x 100 60

def valid (hint f : ℕ → ℕ) (n : ℕ) : Bool :=
  let t := modulus hint f n 17 n
  t != 0 && f n == (f (n-1)/t+1)*t && (f n != f (n-1)+1 || t == 1) &&
    passes n (f n)

def block (hint f : ℕ → ℕ) (start : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => block hint f start i && valid hint f (start+i+1)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- From 62501 onward every proper divisor lies in the verified prefix.
A zero accumulator is absorbing and signals a failed check. -/
def advance (hint f : ℕ → ℕ) (start seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | i+1 =>
    let v := advance hint f start seed i
    let t := modulus hint f (start+i+1) 17 (start+i+1)
    let u := (v/t+1)*t
    if v != 0 && t != 0 && (u != v+1 || t == 1) && passes (start+i+1) u then u else 0

def verified (hint f seed : ℕ → ℕ) (i : ℕ) : Bool :=
  let t := advance hint f (62500+500*i) (seed i) 500
  t != 0 && t == seed (i+1)

def sequence (hint f seed : ℕ → ℕ) (start : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => sequence hint f seed start i && verified hint f seed (start+i)

end A211384Certificate
