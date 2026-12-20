import A211384Track22FiniteGreedyOriginBid

/-!
# Keep all the powers of any prime newly supplied above a chosen cutoff
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originShield (x y b : Nat) :=
  Nat.gcd x ((residual y (Nat.lcmUpto b))^x)

theorem origin_shield_intact (hx : 0<x) (ht : IsPrime t)
    (hh : t^n∣x) (hn : t∣residual y (Nat.lcmUpto b)) :
    t^n∣originShield x y b := by
  have he := Nat.le_of_dvd hx hh
  have ha : n≤x := by have := Nat.lt_pow_self ht.large (n:=n);omega
  exact Nat.dvd_gcd hh (Nat.dvd_trans (Nat.pow_dvd_pow _ ha) (pow_dvd_pow_of_dvd hn x))

theorem origin_shield_absent (hy : 0<y) (ht : IsPrime t)
    (hn : 0<n) (hh : t^n∣originShield x y b) :
    ∃ k, 0<k ∧ b<t^k ∧ t^k∣y := by
  have he := (prime_iff.mp ht).dvd_of_dvd_pow (Nat.dvd_trans
    (dvd_pow_self _ hn.ne') (Nat.dvd_trans hh (Nat.gcd_dvd_right ..)))
  have hl := Nat.lcmUpto_pos b
  have hn' : ¬t^((Nat.lcmUpto b).factorization t+1)∣Nat.lcmUpto b := by
    rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization hl.ne']
    omega
  have hm : (Nat.lcmUpto b).factorization t < y.factorization t := by
    have hv := Nat.factorization_mul (Nat.pos_of_dvd_of_pos (residual_dvd y
      (Nat.lcmUpto b)) hy).ne' (Nat.gcd_pos_of_pos_left (Nat.lcmUpto b) hy).ne'
    rw [residual_mul,Nat.factorization_gcd hy.ne' hl.ne'] at hv
    have hg := DFunLike.congr_fun hv t
    have hu := ((prime_iff.mp ht).dvd_iff_one_le_factorization
      (Nat.pos_of_dvd_of_pos (residual_dvd ..) hy).ne').mp he
    simp only [Finsupp.add_apply,Finsupp.inf_apply] at hg
    omega
  exact ⟨_,Nat.succ_pos _,Nat.lt_of_not_ge (fun hh=>hn'
    (tie_lcm_dvd (Nat.pow_pos (Nat.zero_lt_of_lt ht.large)) hh)),
    ((prime_iff.mp ht).pow_dvd_iff_le_factorization hy.ne').mpr hm⟩

end A211384Rounding
#print axioms A211384Rounding.origin_shield_intact
#print axioms A211384Rounding.origin_shield_absent
