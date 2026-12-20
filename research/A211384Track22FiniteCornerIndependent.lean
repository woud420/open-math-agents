import A211384Track22FiniteCornerShade

/-!
# A pair outside both sets of covered terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_rest_surplus (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) (hd : 0<b) (hv : 0<v)
    (hr : z≤r*z.totient) (hc : 0<c) (ht : b^(2*z.log2-1)*(v*c)<requirement p q z) :
    ∃ i j, CornerIndex z i ∧ CornerIndex z j ∧
      ¬cornerRaw p q z i j∣v ∧ c<cornerCut p q z b (i,j)^cornerCost r z i j := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt hz
  have he : 0<∏ u∈cornerPairs z,cornerRest p q z b v u := by
    apply Finset.prod_pos
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := (corner_pairs_iff hz').mp hij
    rw [cornerRest]
    split
    · exact Nat.zero_lt_one
    have hv := Nat.dvd_trans (corner_new_raw hp' hq' hi.1 hj.1)
      (corner_raw_need hp' hq' hz' hi hj)
    exact Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (Nat.pos_of_dvd_of_pos hv (requirement_pos hp' hq' hz'))
  have hu := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le ht
    (Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos hd) (Nat.mul_pos hv he))
      (corner_rest_cap hp hq hz' ha hb b v))))
  obtain ⟨i,j,hi,hj,hl⟩ := corner_cost_surplus hz _ hr hu
  rw [cornerRest] at hl
  split at hl
  · rw [Nat.one_pow] at hl
    omega
  exact ⟨i,j,hi,hj,by assumption,hl⟩

theorem corner_rest_independent (hp : 1<p) (hq : 1<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hl : ¬cornerRaw p q z i j∣u*v) :
    i∈tieSupply p z (u*a z) ∧ j∈tieSupply q z (v*a z) := by
  have h₁ := in_modulus hp (Nat.mul_pos (by omega : 0<q) hz)
  have h₂ := in_modulus hq (Nat.mul_pos (by omega : 0<p) hz)
  rw [←Nat.mul_assoc p] at h₁
  rw [←Nat.mul_assoc q,Nat.mul_comm q p] at h₂
  rw [corner_raw_spec (by omega : 0<p) (by omega : 0<q) hi hj] at hl
  refine ⟨tie_supply_iff.mpr ⟨hi.1,hi.2.1,hi.2.2,fun he=>hl ?_⟩,
    tie_supply_iff.mpr ⟨hj.1,hj.2.1,hj.2.2,fun he=>hl ?_⟩⟩
  · rw [CornerCovered,cornerBase,Nat.mul_mul_mul_comm]
    exact Nat.mul_dvd_mul he (Nat.dvd_trans
      (Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ hj.2.2)) h₁) (Nat.dvd_mul_left ..))
  rw [CornerCovered,cornerBase,Nat.mul_comm u v,Nat.mul_mul_mul_comm,Nat.mul_comm (v*a z)]
  exact Nat.mul_dvd_mul (Nat.dvd_trans
    (Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ hi.2.2)) h₂) (Nat.dvd_mul_left ..)) he

end A211384Rounding
#print axioms A211384Rounding.corner_rest_surplus
#print axioms A211384Rounding.corner_rest_independent
