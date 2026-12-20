import A211384Track22FiniteSpanNearMinimum

/-!
# Excluding small multiples of five distinct odd primes at the two positions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def nearPrimes : List Nat :=
  [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]

def nearTest (m : Nat) : Bool :=
  (List.range (9897612/m+1)).all fun i=>
    decide (i=0 ∨ ((m*i+1)%1155≠0 ∧ (m*i+2)%1155≠0 ∧
      (m*i+1)%1365≠0 ∧ (m*i+2)%1365≠0))

def nearSearch (p : Nat) : Bool :=
  nearPrimes.all fun r=> if r≤p ∨ r<17 ∨ 9897612<p*r^4 then true else
    nearPrimes.all fun s=> if s≤r ∨ 9897612<p*r*s^3 then true else
      nearPrimes.all fun t=> if t≤s ∨ 9897612<p*r*s*t^2 then true else
        nearPrimes.all fun u=> if u≤t ∨ 9897612<p*r*s*t*u then true else
          nearTest (p*r*s*t*u)

set_option maxHeartbeats 3000000 in
theorem near_primes : (List.range 123).all (fun i=>
    decide (11≤ i → Nat.Prime i → i∈nearPrimes)) = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
theorem near_search : nearPrimes.all (fun p=>if 25<p then true else nearSearch p)=true := by
  decide +kernel

end A211384Rounding
#print axioms A211384Rounding.near_primes
#print axioms A211384Rounding.near_search
