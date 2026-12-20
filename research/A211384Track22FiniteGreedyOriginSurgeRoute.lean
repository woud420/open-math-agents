import A211384Track22FiniteGreedyOriginSurgePair

/-!
# Every prime power of the combined excess appears in a single earlier pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_surplus_routes (hp : IsPrime p) (hq : 0<q) (hz : 0<z)
    (he : a (q*z)=modulus (q*z)) (ht : IsPrime t) (hn : 0<n)
    (hd : t^n∣originSurplus p q z b) :
    ∃ i∈originCaps p z,OriginSurgePair p q (z/i) i b t n := by
  let c := (originCaps p z).lcm (originSurge p q z)
  have hc : 0<c := by
    apply Nat.pos_of_ne_zero
    rw [Finset.lcm_ne_zero_iff]
    exact fun _ hi=>(origin_surge_pos (Nat.zero_lt_of_lt hp.large) hq
      ((origin_caps_iff hz).mp hi).1.1.1).ne'
  have hb := Nat.pow_pos (n:=(q*z).log2+2) (Nat.lcmUpto_pos b)
  let w := ((q*z).log2+2)*(Nat.lcmUpto b).factorization t
  have hw : w+n ≤ c.factorization t := by
    rw [originSurplus,(prime_iff.mp ht).pow_dvd_iff_le_factorization
      (Nat.pos_of_dvd_of_pos (residual_dvd ..) hc).ne',originGlobal,joint_value_residual hc hb,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hd
    change n≤c.factorization t-w at hd
    omega
  obtain ⟨i,hi,hv⟩ := origin_bloc_choose hc ht (by omega : 0<w+n)
    (((prime_iff.mp ht).pow_dvd_iff_le_factorization hc.ne').mpr hw)
  obtain ⟨⟨hi',hr⟩,hne⟩ := (origin_caps_iff hz).mp hi
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization
    (origin_surge_pos (Nat.zero_lt_of_lt hp.large) hq hi'.1).ne'] at hv
  refine ⟨i,hi,origin_surge_pair hp hr (fun h=>hne (dvd_of_eq h)) hq hi'.1 ht hn ?_ ?_⟩
  · rw [Nat.mul_left_comm,hi'.complement.2.2]
    exact he
  apply le_trans _ hv
  refine Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right ?_ _)) _
  rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact Nat.log_mono_right (Nat.mul_le_mul_left _ hi'.2.1.le)

end A211384Rounding
#print axioms A211384Rounding.origin_surplus_routes
