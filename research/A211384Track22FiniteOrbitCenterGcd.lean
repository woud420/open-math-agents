import A211384Track22FiniteOrbitCenterFee
import A211384Track22FiniteCofaceMirrorSide
import A211384Track22FiniteGreedyOriginQuadAllowance

/-!
# A large gcd forces two incomparable earlier greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_center_gcd (hp : IsPrime p) (hr : IsPrime r) (hne : r≠p) (hx : 0<x)
    (hl : p*x≤n) (hh : r*x≤n)
    (hm : ∀ t, IsPrime t → ¬MirrorClash (p*x) (r*x) b t) :
    G p r x∣mirrorAllowance b n := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hr' := Nat.zero_lt_of_lt hr.large
  have hv := q_pos hp' hx
  have hu := q_pos hr' hx
  have ht := Nat.gcd_pos_of_pos_left (Q r x) hv
  apply (Nat.factorization_le_iff_dvd ht.ne' (origin_quad_positive b n).ne').mp
  intro t
  change (G p r x).factorization t≤(mirrorAllowance b n).factorization t
  by_cases ht' : Nat.Prime t
  · have ht'' := prime_iff.mpr ht'
    have ha := mirror_gcd_bound ht'' (Nat.mul_pos hp' hx) (Nat.mul_pos hr' hx) hl hh (hm t ht'')
    rw [Nat.gcd_mul_right,
      ((Nat.coprime_primes (prime_iff.mp hp) (prime_iff.mp hr)).mpr hne.symm).gcd_eq_one,
      Nat.one_mul,mirror_q_sum hp' hx,mirror_q_sum hr' hx] at ha
    rw [G,Nat.factorization_gcd hv.ne' hu.ne',Finsupp.inf_apply,mirror_account]
    omega
  have he : (G p r x).factorization t=0 := by
    by_contra! hu
    exact ht' (Nat.prime_of_mem_primeFactors (by rwa [←Nat.support_factorization,
      Finsupp.mem_support_iff]))
  rw [he]
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_center_gcd
