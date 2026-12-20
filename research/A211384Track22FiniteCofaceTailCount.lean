import A211384Track22FiniteJointLossTagFamily
import A211384Track22FiniteReturnWeight

/-!
# Counting the primes beyond a common power threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tail_count (hp : 1<p) (hz : 0<z) {l : Finset Nat}
    (hl : l⊆z.primeFactors) (hr : ∀ r∈l,p^k<r) :
    k*l.card≤Nat.log p z := by
  apply Nat.le_log_of_pow_le hp
  rw [Nat.pow_mul,←Finset.prod_const]
  apply le_trans (Finset.prod_le_prod' (s:=l) (g:=fun i=>i)
    (fun i hi=>(hr i hi).le))
  exact Nat.le_of_dvd hz (Nat.dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hl)
    (Nat.prod_primeFactors_dvd z))

def tailCut (p z m : Nat) := Nat.sqrt (m*Nat.log p z)+1

theorem tail_count_cut (hp : 1<p) (hz : 0<z) {l : Finset Nat}
    (hl : l⊆z.primeFactors) (hr : ∀ r∈l,p^(tailCut p z m+1)<r) :
    m*l.card<tailCut p z m := by
  have hw := tail_count hp hz hl hr
  have hv : m*Nat.log p z<tailCut p z m * tailCut p z m :=
    Nat.lt_succ_sqrt _
  apply Nat.lt_of_mul_lt_mul_left (a:=tailCut p z m)
  rw [Nat.mul_left_comm]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left m
    (le_trans (Nat.mul_le_mul_right l.card (Nat.le_succ _)) hw)) hv

end A211384Rounding
#print axioms A211384Rounding.tail_count
#print axioms A211384Rounding.tail_count_cut
