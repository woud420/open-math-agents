import A211384Track22FiniteGreedyOriginWidePayCount

/-!
# The top quotient either needs many primes or a large multiplier excess
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

theorem origin_pay_product (hn : 0<n) (hd : x∣n) (z v : Nat) :
    (v+1)^(originPaySet n z v x).card≤originDebt n/originDebt x*residual (a n) (a x) := by
  rw [origin_debt_jump hn hd,←Finset.prod_const]
  let S := originPaySet n z v x
  have h₁ : S⊆n.divisors \ x.divisors := by
    intro d h
    obtain ⟨h,_,hx,_⟩ := Finset.mem_filter.mp h
    exact Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr
      ⟨(Nat.mem_properDivisors.mp h).1,hn.ne'⟩,fun h=>hx (Nat.mem_divisors.mp h).1⟩
  apply le_trans _ (Nat.le_of_dvd _ (Finset.prod_dvd_prod_of_subset _ _ multiplier h₁))
  · exact Finset.prod_le_prod' (fun d h=>(Finset.mem_filter.mp h).2.2.2)
  exact Finset.prod_pos fun d h=>mul_pos_of_step
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_sdiff.mp h).1).1 hn)

theorem OriginFace.debt (o : OriginFace n x c K) (h : Prior n) (hn : 0<n)
    (hz : 1<z) (hl : n<2^k*z) (hi : i<K.card)
    (hb : 0<b) (hv : 0<v)
    (hc : (a (z-1)*v^k)^(residual (Q (n/x) x) b).primeFactors.card*b≤c)
    (hm : m*(residual (Q (n/x) x) b).primeFactors.card< i) :
    (v+1)^(K.card.choose i)≤(originDebt n/originDebt x*residual (a n) (a x))^
      ((K.card-(m+1)).choose (i-(m+1))) := by
  have h₁ := o.count h hn hz hl hi hb hv hc hm
  rw [Nat.mul_comm] at h₁
  apply le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) h₁)
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (origin_pay_product hn (dvd_trans (Nat.dvd_mul_left ..) o.total) z v) _

end A211384Rounding
#print axioms A211384Rounding.origin_pay_product
#print axioms A211384Rounding.OriginFace.debt
