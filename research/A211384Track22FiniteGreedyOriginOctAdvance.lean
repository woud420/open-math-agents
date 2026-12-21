import A211384Track22FiniteGreedyOriginOctOrder

/-!
# A further quotient power paid only by primes below the new cutoff
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.origin_oct_advance (h : Prior n)
    (hp : IsPrime p) (hz : 0<z) (hn : z≤n)
    (hs : SmallFour z) (ho : 2<p)
    (ht : ∀ r∈z.primeFactors,p^k<r) :
    (∏ r∈z.primeFactors,Q p (z/r))^(k+1)*(∏ r∈z.primeFactors,a (z/r))≤
      a (z-1)^z.primeFactors.card*(∏ r∈originOctBand z (p^(k+1)),Q p (z/r)) := by
  rw [←Finset.prod_pow,←Finset.prod_mul_distrib,←Finset.prod_const,
    originOctBand,Finset.prod_filter,←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro r hr
  split
  · have hv := h.rung_repeat hp hz hn hs hr (by decide : 0<1)
      (k:=k) (by rw [Nat.mul_one];exact ht r hr) ho
    rw [Nat.one_mul] at hv
    rw [Nat.pow_succ,Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ hv
  rename_i h₁
  rw [Nat.mul_one]
  simpa only [Nat.one_mul] using h.rung_repeat hp hz hn hs hr (by decide : 0<1)
    (k:=k+1) (by rw [Nat.mul_one];omega) ho

theorem Prior.origin_oct_payment (h : Prior n)
    (hp : IsPrime p) (hz : 0<z) (hn : z≤n)
    (hs : SmallFour z) (ho : 2<p)
    (ht : ∀ r∈z.primeFactors,p^k<r) :
    (∏ r∈originOctBand z b,Q p (z/r))^k*(∏ r∈originOctBand z b,a (z/r))≤
      a (z-1)^(originOctBand z b).card := by
  rw [←Finset.prod_pow,←Finset.prod_mul_distrib,←Finset.prod_const]
  apply Finset.prod_le_prod'
  intro r hr
  have h₁ := (Finset.mem_filter.mp hr).1
  simpa only [Nat.one_mul] using h.rung_repeat hp hz hn hs h₁ (by decide : 0<1)
    (k:=k) (by rw [Nat.mul_one];exact ht _ h₁) ho

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_oct_advance
#print axioms A211384Rounding.Prior.origin_oct_payment
