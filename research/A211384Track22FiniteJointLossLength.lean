import A211384Track22FiniteJointLossTiny

/-!
# Counting the remaining multiplicity levels after paying the small primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointLength (x : Nat) := x.primeFactorsList.length

theorem joint_length_sum (x : Nat) :
    jointLength x=∑ r∈x.primeFactors, x.factorization r := by
  unfold jointLength
  simp only [←Nat.primeFactorsList_count_eq,Nat.primeFactors,List.sum_toFinset_count_eq_length]

theorem joint_length_le (hx : 0<x)
    (he : ∀ r∈x.primeFactors,r<2^v → x.factorization r<2^m) :
    v*jointLength x≤v*2^m*2^v+x.log2 := by
  have hh : ∀ r∈x.primeFactors, 2^(v*x.factorization r)≤
      (if r<2^v then 2^(v*2^m) else 1)*r^x.factorization r := by
    intro r hr
    split
    · rename_i h
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ (he r hr h).le))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.mem_primeFactors.mp hr).1.pos))
    rename_i h
    rw [Nat.one_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have hl := Finset.prod_le_prod' hh
  rw [Finset.prod_pow_eq_pow_sum,←Finset.mul_sum,←joint_length_sum,
    Finset.prod_mul_distrib,←Finset.prod_filter,Finset.prod_const,
    ←Nat.prod_primeFactors_pow_factorization hx.ne',←Nat.pow_mul] at hl
  have hv : (x.primeFactors.filter (fun r=>r<2^v)).card≤2^v := by
    simpa only [Finset.card_range] using Finset.card_le_card
      (show x.primeFactors.filter (fun r=>r<2^v)⊆Finset.range (2^v) from
        fun _ hr=>Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
  have ht := Nat.lt_of_le_of_lt hl (Nat.mul_lt_mul_of_le_of_lt
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left (v*2^m) hv))
    (Nat.lt_log2_self (n:=x)) (Nat.two_pow_pos _))
  rw [←Nat.pow_add] at ht
  by_contra! hh
  exact Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega)) ht

theorem joint_length_mul (hx : 0<x) (hy : 0<y) :
    jointLength (x*y)=jointLength x+jointLength y := by
  rw [jointLength,(Nat.perm_primeFactorsList_mul hx.ne' hy.ne').length_eq,List.length_append]
  rfl

theorem joint_length_pos (hx : 1<x) : 0<jointLength x := by
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (by omega : x≠1)
  exact List.length_pos_of_mem ((Nat.mem_primeFactorsList_iff_dvd (by omega : x≠0) hr).mpr hd)

end A211384Rounding
#print axioms A211384Rounding.joint_length_sum
#print axioms A211384Rounding.joint_length_le
#print axioms A211384Rounding.joint_length_mul
#print axioms A211384Rounding.joint_length_pos
