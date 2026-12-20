import A211384Track22FiniteTieParentFee

/-!
# Charging just the unmatched terms in every greedy modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieCostList (z : Nat) : List Nat :=
  if 2∣z then 2::(tieRoots (z/2)).sort (· ≤ ·)
  else z.primeFactors.sort (· ≤ ·)

def tieCostSum (z : Nat) :=
  ((tieCostList z).map (fun r=>tieBits (z/r))).sum

theorem tie_parent_binary (hx : 0<x) :
    modulus (2*x)≤ (∏ r∈tieRoots x, a ((2*x)/r))*a x := by
  let C := ∏ r∈tieOddSet x, Q 2 (x/r)
  have hC : 0<C := Finset.prod_pos (fun _ hr=>q_pos (by decide) (tie_odd_index hr).2)
  have hd : K 2 x∣C := by
    by_contra! hh
    obtain ⟨r,i,hr,hn,he,hv⟩ := factor_missing twoPrime hx hh
    have hm := tie_odd_prime (Nat.mem_primeFactors.mpr
      ⟨prime_iff.mp hr,show r∣x from ⟨i,he⟩,hx.ne'⟩) hn
    have ht := Finset.dvd_prod_of_mem (fun r=>Q 2 (x/r)) hm
    rw [show x/r=i by rw [he,Nat.mul_div_cancel_left _ (by have := hr.large;omega)]] at ht
    exact hv (Nat.dvd_trans (residual_dvd ..) ht)
  rw [←pitch (by decide : 1<2) hx]
  refine Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_dvd hC hd)
    (Nat.le_trans (tie_parent_fee x) (Finset.prod_le_prod' ?_)))
  intro r hr
  have := (tie_odd_index (Finset.mem_filter.mp hr).1).1
  apply term_mono
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)

theorem tie_sum_sort (s : Finset Nat) (f : Nat → Nat) :
    ((s.sort (· ≤ ·)).map f).sum=∑ r∈s, f r := by
  rw [((Finset.sort_perm_toList s _).map f).sum_eq,Finset.sum_map_toList]

theorem tie_parent_modulus (hz : 0<z) : modulus z≤2^tieCostSum z := by
  rw [tieCostSum,tieCostList]
  split
  · rename_i he
    obtain ⟨x,rfl⟩ := he
    have hx : 0<x := by omega
    rw [Nat.mul_div_cancel_left _ (by decide),List.map_cons,List.sum_cons,Nat.mul_div_cancel_left _ (by decide),
      tie_sum_sort,Nat.pow_add,Nat.mul_comm _ (2^_)]
    apply Nat.le_trans (tie_parent_binary hx)
    rw [←Finset.prod_pow_eq_pow_sum]
    exact Nat.mul_le_mul (Finset.prod_le_prod' (fun _ _=>Nat.lt_log2_self.le)) Nat.lt_log2_self.le
  rw [tie_sum_sort]
  exact tie_mass_modulus hz

end A211384Rounding
#print axioms A211384Rounding.tie_parent_binary
#print axioms A211384Rounding.tie_parent_modulus
