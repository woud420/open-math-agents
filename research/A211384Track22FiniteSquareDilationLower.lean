import A211384Track22FiniteSquareDilationCover

/-!
# Prime counts force a large doubling record
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


theorem dilation_primes (hn : 4≤N) (hk : 2*N≤2^k) :
    N<k*#(2*N).primesLE := by
  have h₁ := Nat.four_pow_lt_mul_centralBinom N hn
  have h₂ : 2^N <Nat.centralBinom N := by
    apply Nat.lt_of_mul_lt_mul_left (a:=N)
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2^N)
      (Nat.le_of_lt (Nat.lt_two_pow_self (n:=N)))) ?_
    rwa [←Nat.mul_pow]
  have h₃ := Nat.le_of_dvd (Nat.lcmUpto_pos (2*N))
    (Chebyshev.choose_dvd_lcmUpto (by omega : N≤2*N))
  rw [←Nat.centralBinom_eq_two_mul_choose,Nat.lcmUpto_eq_prod_pow_log] at h₃
  have h₄ : (∏ p∈(2*N).primesLE,p^Nat.log p (2*N))≤∏ _∈(2*N).primesLE,2^k :=
    Finset.prod_le_prod' (fun p _=>Nat.le_trans (Nat.pow_log_le_self p (by omega)) hk)
  rw [prod_const,←Nat.pow_mul] at h₄
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (Nat.lt_of_lt_of_le h₂ (Nat.le_trans h₃ h₄))

theorem dilation_toll (hm : J^2≤M) (hj : 37≤J) (hb : J*B=12*M)
    (hd : 36*(2*N)≤J*d) (hd' : d≤2*N) (hn : 2*N=M*D) (hv : 1≤D)
    (hw : 2*(2*N)≤W) (hk : 2*M*(2*N)≤W) (hc : BinaryCap r W)
    (hh : 2^m*(2*(2*N))≤W) (ht : 2*M≤2^(m+1))
    (hr : 2≤r) (hw' : W≤2^(l+1)) (hn' : 4≤N) (hl : 2*N≤2^k) :
    N<k*(3+6*J^4*D+(d+4*M*r^(m+1))*((l+2)*(Nat.log 2 r+1)+1)) := by
  have h₁ := dilation_total hm hj hb hd hd' hn hv hw hk hc hh ht
  have h₂ := dilation_ceiling hc hr (by omega) hw'
  exact Nat.lt_of_lt_of_le (dilation_primes hn' hl) (Nat.mul_le_mul_left _
    (Nat.le_trans h₁ (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_right h₂ _)) _)))

end A211384Rounding
#print axioms A211384Rounding.dilation_primes
#print axioms A211384Rounding.dilation_toll
