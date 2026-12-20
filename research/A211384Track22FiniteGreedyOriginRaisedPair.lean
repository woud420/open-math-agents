import A211384Track22FiniteGreedyOriginRaisedSupply

/-!
# A large common factor beyond the base comes from two incomparable multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_raised_off (hp : IsPrime p) (hr : IsPrime r) (hne : p≠r)
    (hx : 0<x) (hu : 0<u) (hu' : u∣x) (hd : v∣x)
    (he : (a x).factorization t<(a (p*u)).factorization t) : ¬p*u∣r*v := by
  intro hh
  have hp' := Nat.zero_lt_of_lt hp.large
  have hd' := Nat.dvd_trans hh (Nat.mul_dvd_mul_left _ hd)
  have hx' : p*u∣x := by
    obtain ⟨w,hw⟩ := hu'
    rw [hw,Nat.mul_comm p u,Nat.mul_left_comm] at hd'
    have hd₀ := Nat.dvd_of_mul_dvd_mul_left hu hd'
    have hd₁ := ((Nat.coprime_primes (prime_iff.mp hp)
      (prime_iff.mp hr)).mpr hne).dvd_of_dvd_mul_left hd₀
    rw [hw,Nat.mul_comm p u]
    exact Nat.mul_dvd_mul_left _ hd₁
  exact Nat.not_le_of_gt he (joint_value_dvd (positive (Nat.mul_pos hp' hu))
    (positive hx) (divides hx') t)

def OriginTwin (p r x b : Nat) :=
  ∃ t n u v,IsPrime t ∧ 0<n ∧ b<t^n ∧ 0<u ∧ u∣x ∧ 0<v ∧ v∣x ∧
    ¬p*u∣r*v ∧ ¬r*v∣p*u ∧ t^n∣multiplier (p*u) ∧ t^n∣multiplier (r*v) ∧
    t^n∣G p r x ∧ t^n∣cofaceFree p x u ∧ t^n∣cofaceFree r x v

theorem origin_raised_one (hp : IsPrime p) (hx : 0<x) (ht : IsPrime t)
    (he : (x.log2+2)*(Nat.lcmUpto b).factorization t<(Q p x).factorization t) :
    ∃ u,0<u ∧ u∣x ∧ (a x).factorization t<(a (p*u)).factorization t ∧
      t^((Nat.lcmUpto b).factorization t+1)∣multiplier (p*u) ∧
      t^((Nat.lcmUpto b).factorization t+1)∣cofaceFree p x u := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hh : (a x).factorization t+(Nat.lcmUpto b).factorization t+
      (x.log2+1)*(Nat.lcmUpto b).factorization t<(a (p*x)).factorization t := by
    rw [←quot p x,origin_value_mul (q_pos hp' hx) (positive hx)]
    rw [show (x.log2+2)*(Nat.lcmUpto b).factorization t=
      (x.log2+1)*(Nat.lcmUpto b).factorization t+(Nat.lcmUpto b).factorization t by ring] at he
    omega
  obtain ⟨u,hu,hd,hw,hf⟩ := origin_raised_large hp hx ht (Nat.le_add_right ..) hh
  refine ⟨u,hu,hd,by omega,hf,?_⟩
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization (coface_free_pos hp' hu).ne',
    cofaceFree,joint_value_residual (positive (Nat.mul_pos hp' hu)) (positive hx)]
  omega

theorem origin_raised_pair (hp : IsPrime p) (hr : IsPrime r) (hne : p≠r)
    (hx : 0<x) (hh : ¬G p r x∣Nat.lcmUpto b^(x.log2+2)) : OriginTwin p r x b := by
  have hv := q_pos (Nat.zero_lt_of_lt hp.large) hx
  have hu := q_pos (Nat.zero_lt_of_lt hr.large) hx
  have hb := Nat.lcmUpto_pos b
  rw [G,←Nat.factorization_prime_le_iff_dvd (Nat.gcd_pos_of_pos_left _ hv).ne'
    (Nat.pow_pos hb).ne'] at hh
  push Not at hh
  obtain ⟨t,ht,he⟩ := hh
  have ht' := prime_iff.mpr ht
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_gcd hv.ne' hu.ne',Finsupp.inf_apply] at he
  obtain ⟨u,hu',hu₀,hu₁,hu₂,hu₃⟩ := origin_raised_one hp hx ht' (lt_min_iff.mp he).1
  obtain ⟨v,hv',hv₀,hv₁,hv₂,hv₃⟩ := origin_raised_one hr hx ht' (lt_min_iff.mp he).2
  have hx' : ¬t^((Nat.lcmUpto b).factorization t+1)∣Nat.lcmUpto b := by
    rw [ht.pow_dvd_iff_le_factorization hb.ne'];omega
  refine ⟨t,_,u,v,ht',Nat.succ_pos _,Nat.lt_of_not_ge (fun h=>hx' (tie_lcm_dvd
    (Nat.pow_pos ht.pos) h)),hu',hu₀,hv',hv₀,origin_raised_off hp hr hne hx hu' hu₀ hv₀ hu₁,
    origin_raised_off hr hp hne.symm hx hv' hv₀ hu₀ hv₁,hu₂,hv₂,?_,hu₃,hv₃⟩
  exact Nat.dvd_gcd (Nat.dvd_trans hu₃ (coface_free_dvd (Nat.zero_lt_of_lt hp.large) hx hu₀))
    (Nat.dvd_trans hv₃ (coface_free_dvd (Nat.zero_lt_of_lt hr.large) hx hv₀))

end A211384Rounding
#print axioms A211384Rounding.origin_raised_pair
