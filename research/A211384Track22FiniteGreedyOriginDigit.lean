import A211384Track22FiniteGreedyOriginTowerSquare

/-!
# Cutting each deleted prime power at the first large digit
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originDigit (r K : Nat) :=
  if h : 1<r then Nat.find (show ∃ e,K≤r^e from ⟨K,Nat.le_of_lt (Nat.lt_pow_self h)⟩) else 0

theorem origin_digit (hr : 1<r) (k : Nat) : k≤r^originDigit r k := by
  rw [originDigit,dif_pos hr]
  exact Nat.find_spec (show ∃ e,k≤r^e from ⟨k,Nat.le_of_lt (Nat.lt_pow_self hr)⟩)

theorem origin_digit_le (hr : 1<r) (he : k≤r^w) : originDigit r k≤w := by
  rw [originDigit,dif_pos hr]
  exact Nat.find_min' _ he

def originLayer (z K : Nat) :=
  z.properDivisors.filter fun i=>∀ r∈z.primeFactors,r^(z/i).factorization r<K

theorem origin_layer_row (hz : 0<z) (hi : i∈originLayer z k) : CornerIndex z i :=
  (corner_row_iff hz).mp (Finset.mem_filter.mp hi).1

theorem origin_layer_digits (hi : i∈originLayer z k) (hr : r∈z.primeFactors) :
    (z/i).factorization r<k.log2+1 := by
  have hh := (Nat.mem_primeFactors.mp hr).1.two_le
  have he := lt_of_le_of_lt (Nat.pow_le_pow_left hh _) ((Finset.mem_filter.mp hi).2 r hr)
  have hk := Nat.zero_lt_of_lt (lt_of_le_of_lt (Nat.zero_le _) he)
  by_contra! ht
  exact Nat.not_lt_of_ge (le_trans (Nat.pow_le_pow_right (by decide : 0<2) ht)
    (le_of_lt he)) ((Nat.log2_lt (by omega : k≠0)).mp (by omega))

theorem origin_layer_inj (hz : 0<z) (hi : i∈originLayer z k) (hj : j∈originLayer z k)
    (he : ∀ r∈z.primeFactors,(z/i).factorization r=(z/j).factorization r) : i=j := by
  have hu := (origin_layer_row hz hi).complement
  have hv := (origin_layer_row hz hj).complement
  have ht : (z/i).factorization=(z/j).factorization := by
    ext r
    by_cases hr : r∈z.primeFactors
    · exact he r hr
    have hx := mt (@Nat.primeFactors_mono (z/i) z hu.2.1 hz.ne' r) hr
    have hy := mt (@Nat.primeFactors_mono (z/j) z hv.2.1 hz.ne' r) hr
    rw [Finsupp.notMem_support_iff.mp hx,Finsupp.notMem_support_iff.mp hy]
  have hp := hu.1
  have hq := hv.1
  have hm : z/i=z/j := by
    apply Nat.dvd_antisymm
    · exact (Nat.factorization_le_iff_dvd (by omega) (by omega)).mp ht.le
    exact (Nat.factorization_le_iff_dvd (by omega) (by omega)).mp ht.ge
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0<z/i)
  exact hu.2.2.trans (by rw [hm];exact hv.2.2.symm)

end A211384Rounding
#print axioms A211384Rounding.origin_layer_inj
