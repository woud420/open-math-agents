import A211384Track22FiniteGreedyOriginRectifyResult

/-!
# A greedy multiplier pays for the entire range of valuation levels it newly supplies
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originBandStart (b t u : Nat) :=
  (modulus u).factorization t - u.log2*(Nat.lcmUpto b).factorization t

def originBandStop (b t u : Nat) :=
  (originScaled 1 1 (Nat.lcmUpto b) u).factorization t

def originBand (b t u : Nat) := Finset.Ico (originBandStart b t u) (originBandStop b t u)

theorem origin_band_width (hu : 0<u) (b t : Nat) :
    (originBand b t u).card≤(originPure (Nat.lcmUpto b) u).factorization t := by
  rw [originBand,Nat.card_Ico,originBandStop,originScaled,origin_leaf_free,
    joint_value_residual (positive hu) (Nat.pow_pos (Nat.lcmUpto_pos _)),
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    ←multiplier_eq hu,origin_value_mul (mul_pos_of_step hu) (modulus_pos _),
    Nat.add_mul,Nat.one_mul,originBandStart,originPure,
    joint_value_residual (mul_pos_of_step hu) (Nat.lcmUpto_pos b)]
  omega

theorem origin_band_source (hi : 0< i)
    (he : k<(originFull i b).factorization t) :
    ∃ u,0<u ∧ u∣i ∧ k∈originBand b t u := by
  obtain ⟨u,hu,hd,hh,hm⟩ := origin_scaled_witness (by decide : 0<1) hi he
  refine ⟨u,hu,hd,Finset.mem_Ico.mpr ⟨?_,hh⟩⟩
  apply Nat.sub_le_iff_le_add.mpr
  apply origin_modulus_bound hu
  intro j hj hl hd'
  have hw := hm j hj hl hd'
  rw [originScaled,origin_leaf_free,joint_value_residual (positive hj) (Nat.pow_pos (Nat.lcmUpto_pos _)),
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hw
  have : (j.log2+1)*(Nat.lcmUpto b).factorization t≤u.log2*(Nat.lcmUpto b).factorization t :=
    Nat.mul_le_mul_right _ (tie_log_drop hj hl hd')
  omega

theorem origin_band_under (hu : 0<u) (hi : 0< i) (hd : u∣i)
    (hk : k∈originBand b t u) : k<(originFull i b).factorization t :=
  lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (joint_value_dvd (origin_scaled_pos (by decide) hu)
    (origin_full_pos hi b) (Finset.dvd_lcm (f:=originScaled 1 1 (Nat.lcmUpto b))
      (Nat.mem_divisors.mpr ⟨hd,hi.ne'⟩)) t)

theorem origin_band_above (hu : 0<u) (hk : k∈originBand b t u) :
    (Nat.lcmUpto b).factorization t < (multiplier u).factorization t := by
  have hh := origin_band_width hu b t
  rw [originPure,joint_value_residual (mul_pos_of_step hu) (Nat.lcmUpto_pos b)] at hh
  have := Finset.card_pos.mpr ⟨k,hk⟩
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_band_width
#print axioms A211384Rounding.origin_band_source
#print axioms A211384Rounding.origin_band_above
