import A211384Track22FiniteGreedyOriginFloor

/-!
# Strip any fixed payment from all prime deletion rows at once
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_floor_spec (hp : 0<p) (hq : 0<q) (hz : 0<z) (hl : ∀ i∈l,0< i) :
    originFloor p q z d l∣b ↔ ∀ i∈l, originFoot p q z i∣b*d := by
  constructor
  · intro hd i hi
    exact (residual_spec (origin_foot_pos hp hq hz (hl _ hi))).mp (Nat.dvd_trans
      (Finset.dvd_lcm (f:=fun i=>residual (originFoot p q z i) d) hi) hd)
  intro hd
  exact Finset.lcm_dvd fun i hi=>
    (residual_spec (origin_foot_pos hp hq hz (hl _ hi))).mpr (hd i hi)

theorem origin_floor_eq (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) (hd : 0<d) :
    originFloor p q z d (primeRows z)=residual (requirement p q z) d := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hl : ∀ i∈primeRows z, CornerIndex z i := fun _ hi=>((prime_rows_iff hz).mp hi).1
  have hv : ∀ i∈primeRows z,0< i := fun i hi=>(hl _ hi).1
  refine Nat.dvd_antisymm (origin_floor_le hp' hq' hz hl) ?_
  rw [residual_spec (requirement_pos hp' hq' hz),corner_exact hp hq hz ha hb]
  apply Finset.lcm_dvd
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := (corner_pairs_iff hz).mp hij
  by_contra! hn
  obtain ⟨t,k,ht,_,hu,hx⟩ := corner_factor (Nat.pos_of_dvd_of_pos
    (corner_raw_need hp' hq' hz hi hj) (requirement_pos hp' hq' hz))
    (Nat.mul_pos (origin_floor_pos hp' hq' hz hv) hd) hn
  obtain ⟨v,hv',hv''⟩ := origin_row_power hp' hq' hz hi hj ht hu
  exact hx (Nat.dvd_trans hv'' ((origin_floor_spec hp' hq' hz hv).mp (Nat.dvd_refl _) v hv'))

theorem origin_prime_count (hz : 0<z) : (primeRows z).card≤z.log2 := by
  refine le_trans (Finset.card_le_card_of_injOn (fun i=>z/i) ?_ ?_) (tie_supply_card hz)
  · exact fun i hi=>((prime_rows_iff hz).mp hi).joint.1
  intro i hi j hj he
  rw [←((prime_rows_iff hz).mp hi).joint.2,←((prime_rows_iff hz).mp hj).joint.2]
  exact congrArg (fun t=>z/t) he

end A211384Rounding
#print axioms A211384Rounding.origin_floor_spec
#print axioms A211384Rounding.origin_floor_eq
#print axioms A211384Rounding.origin_prime_count
