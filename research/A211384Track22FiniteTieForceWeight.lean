import A211384Track22FiniteTieForce

/-!
# Distributing cofactor deletions according to full prime powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieHalf (x r : Nat) := r^((x.factorization r+1)/2)

def tieWeight (x r : Nat) := (r^x.factorization r).log2

def tieTotal (x : Nat) := ∑ r ∈ x.primeFactors, tieWeight x r

theorem tie_half_bounds (hr : r∈x.primeFactors) :
    r≤tieHalf x r ∧ tieHalf x r∣x ∧ r^x.factorization r≤tieHalf x r^2 := by
  obtain ⟨ht,hd,hn⟩ := Nat.mem_primeFactors.mp hr
  have he := ht.factorization_pos_of_dvd hn hd
  unfold tieHalf
  refine ⟨Nat.le_self_pow (by omega) _,(ht.pow_dvd_iff_le_factorization hn).mpr
    (by omega),?_⟩
  rw [←Nat.pow_mul]
  exact Nat.pow_le_pow_right ht.pos (by omega)

theorem tie_half_missing (hr : r∈x.primeFactors) (hi : i∣x)
    (hh : ¬i∣x/tieHalf x r) : r^x.factorization r∣i^2 := by
  obtain ⟨ht,hd,hn⟩ := Nat.mem_primeFactors.mp hr
  have he := ht.factorization_pos_of_dvd hn hd
  have hv := Nat.pos_of_dvd_of_pos hi (by omega : 0<x)
  have hu : ¬tieHalf x r∣x/i := by
    rintro ⟨u,hu⟩
    have hg := Nat.div_mul_cancel hi
    rw [hu,Nat.mul_assoc] at hg
    apply hh
    have h₁ : 0<tieHalf x r := Nat.lt_of_lt_of_le ht.pos (tie_half_bounds hr).1
    rw [show x/tieHalf x r=u*i from by nth_rw 1 [←hg];rw [Nat.mul_div_cancel_left _ h₁]]
    exact Nat.dvd_mul_left ..
  have hl : (x/i).factorization r<(x.factorization r+1)/2 :=
    Nat.lt_of_not_ge (fun hh=>hu ((ht.pow_dvd_iff_le_factorization (by
      have hx := Nat.div_mul_cancel hi
      intro he
      rw [he,Nat.zero_mul] at hx
      omega)).mpr hh))
  rw [Nat.factorization_div hi,Finsupp.tsub_apply] at hl
  rw [ht.pow_dvd_iff_le_factorization (by positivity),Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  omega

theorem tie_total_upper (hx : 0<x) : x≤2^(2*tieTotal x) := by
  calc
    x = ∏ r ∈ x.primeFactors, r^x.factorization r :=
      Nat.prod_primeFactors_pow_factorization hx.ne'
    _ ≤ ∏ r ∈ x.primeFactors, 2^(2*tieWeight x r) := by
      apply Finset.prod_le_prod'
      intro r hr
      have hh := Nat.lt_log2_self (n:=r^x.factorization r)
      have ht := Nat.mem_primeFactors.mp hr
      have hl := Nat.le_self_pow (ht.1.factorization_pos_of_dvd ht.2.2 ht.2.1).ne' r
      have hw := ht.1.two_le
      have hv : 0<tieWeight x r := by
        unfold tieWeight
        by_contra! hv
        rw [show (r^x.factorization r).log2=0 by omega] at hh
        omega
      exact Nat.le_trans hh.le (Nat.pow_le_pow_right (by decide)
        (by unfold tieWeight at *;omega))
    _ = _ := by rw [tieTotal,Finset.mul_sum,Finset.prod_pow_eq_pow_sum]

end A211384Rounding
#print axioms A211384Rounding.tie_half_bounds
#print axioms A211384Rounding.tie_half_missing
#print axioms A211384Rounding.tie_total_upper
