import A211384Track22FiniteSpanGridTable

/-!
# Prime powers of each cofactor contribute to the same denominator
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i j : Nat}

def spanRung (p x i r : Nat) :=
  if (x/i).factorization r=0 then 0 else spanClimb p r ((x/i).factorization r).log2

def spanStairs (p x i : Nat) := ∑ r∈x.primeFactors,spanRung p x i r

theorem span_level_fund (hp : 0<p) (hx : 0<x) (hi : i∣x) (_hr : r∈x.primeFactors)
    (hd : spanLevel r j∣x/i) :
    tieAt p x i^spanClimb p r j∣spanEntry p x r j := by
  have hv := Nat.pos_of_dvd_of_pos hi hx
  have hh := Nat.dvd_trans hd (Nat.div_dvd_of_dvd hi)
  have ht : i∣x/spanLevel r j := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_dvd_of_pos hh hx)
    rw [Nat.mul_div_cancel' hh]
    exact Nat.dvd_trans (Nat.mul_dvd_mul_right hd _) (by rw [Nat.div_mul_cancel hi])
  apply pow_dvd_pow_of_dvd
  apply (residual_spec (positive (Nat.mul_pos hp hv))).mpr
  apply Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ ht))
  rw [←quot]
  exact Nat.mul_dvd_mul_left _ (divides (Nat.div_dvd_of_dvd hh))

theorem span_rung_fund (hp : 0<p) (hx : 0<x) (hi : i∣x) (hr : r∈x.primeFactors) :
    tieAt p x i^spanRung p x i r∣spanColumn p x r := by
  rw [spanRung]
  split
  · rw [Nat.pow_zero];exact Nat.one_dvd _
  rename_i h
  have hv := Nat.pos_of_dvd_of_pos hi hx
  have hu := Nat.div_pos (Nat.le_of_dvd hx hi) hv
  have hm := Nat.log2_self_le h
  have hd := ((Nat.mem_primeFactors.mp hr).1.pow_dvd_iff_le_factorization hu.ne').mpr hm
  have hl : ((x/i).factorization r).log2<spanLadder x r := by
    rw [spanLadder,Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    apply Nat.lt_succ_of_le
    apply Nat.log_mono_right
    rw [Nat.factorization_div hi,Finsupp.tsub_apply]
    omega
  exact Nat.dvd_trans (span_level_fund (j:=((x/i).factorization r).log2) hp hx hi hr hd)
    (Finset.dvd_prod_of_mem (fun j=>spanEntry p x r j) (Finset.mem_range.mpr hl))

theorem span_stairs_fund (hp : 0<p) (hx : 0<x) (hi : i∣x) :
    tieAt p x i^spanStairs p x i∣spanTable p x := by
  rw [spanStairs,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun _ hr=>span_rung_fund hp hx hi hr

theorem span_rung_cover (hp : 0<p) (hr : r∈x.primeFactors) :
    r^((x/i).factorization r) ≤ (2*p+1)^(2*(spanRung p x i r+1)) := by
  rw [spanRung]
  split
  · rename_i h
    rw [h,Nat.pow_zero]
    exact Nat.pow_pos (by omega)
  have h₀ := Nat.lt_log2_self (n:=(x/i).factorization r)
  rw [Nat.pow_succ] at h₀
  have h₁ := Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hr).1.pos h₀.le
  rw [Nat.pow_mul] at h₁
  apply Nat.le_trans h₁
  rw [Nat.mul_comm 2 (spanClimb .. + 1), Nat.pow_mul _ _ 2]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by omega : 1<2*p+1) _).le _

theorem span_stairs_cover (hp : 0<p) (hx : 0<x) (hi : i∣x) :
    x/i≤(2*p+1)^(2*(spanStairs p x i+x.primeFactors.card)) := by
  have hv := Nat.pos_of_dvd_of_pos hi hx
  have hu := Nat.div_pos (Nat.le_of_dvd hx hi) hv
  have h₁ := Finset.prod_le_prod' (s:=x.primeFactors)
    (fun r hr=>span_rung_cover (i:=i) hp hr)
  rw [Finset.prod_pow_eq_pow_sum,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    smul_eq_mul,Nat.mul_one] at h₁
  apply Nat.le_trans _ h₁
  conv => lhs;rw [Nat.prod_primeFactors_pow_factorization hu.ne']
  apply Finset.prod_le_prod_of_subset_of_one_le'
    (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hi) hx.ne')
  exact fun _ hr _=>Nat.pow_pos (Nat.mem_primeFactors.mp hr).1.pos

end A211384Rounding
#print axioms A211384Rounding.span_stairs_fund
#print axioms A211384Rounding.span_stairs_cover
