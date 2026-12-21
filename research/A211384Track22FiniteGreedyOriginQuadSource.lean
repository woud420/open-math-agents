import A211384Track22FiniteGreedyOriginQuadDelta

/-!
# A first strict crossing above any valuation threshold yields an actual earlier multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def OriginQuadSource (b t k i u : Nat) :=
  0<u ∧ u∣i ∧ k<(originScaled 1 1 (Nat.lcmUpto b) u).factorization t ∧
    (Nat.lcmUpto b).factorization t < (multiplier u).factorization t

theorem origin_quad_source (hi : 0< i)
    (he : k<(originDamped 1 1 (Nat.lcmUpto b) i).factorization t) :
    ∃ u,OriginQuadSource b t k i u := by
  obtain ⟨u,hu,hd,hh,hm⟩ := origin_scaled_witness (by decide : 0<1) hi he
  exact ⟨u,hu,hd,hh,origin_leaf_step hu (Nat.lcmUpto_pos b) hm hh⟩

theorem OriginQuadSource.high (hu : OriginQuadSource b t k x u) (hi : 0< i) (hd : u∣i) :
    k<(originDamped 1 1 (Nat.lcmUpto b) i).factorization t := by
  exact lt_of_lt_of_le hu.2.2.1 (joint_value_dvd (origin_scaled_pos (by decide) hu.1)
    (origin_damped_pos (by decide) hi) (Finset.dvd_lcm (f:=originScaled 1 1 (Nat.lcmUpto b))
      (Nat.mem_divisors.mpr ⟨hd,hi.ne'⟩)) t)

theorem OriginQuadSource.exclusive (hu : OriginQuadSource b t k x u)
    (hp : 0<p) (hz : 0<z) (hl : l⊆primeRows z)
    (hh : originQuadRest p b i t l≤k) : ∀ j∈l,j≠i → ¬u∣p*j := by
  intro j hj hne hd
  have hx := Nat.mul_pos hp ((prime_rows_iff hz).mp (hl hj)).1.1
  have hv := origin_leaf_positive hp hz (Finset.Subset.trans (Finset.erase_subset i l) hl) b
  have he := hu.high hx hd
  exact Nat.not_le_of_gt he (le_trans (joint_value_dvd (origin_damped_pos (by decide) hx) hv
    (Finset.dvd_lcm (f:=originLeafD p b) (Finset.mem_erase.mpr ⟨hne,hj⟩)) t) hh)

theorem origin_quad_other (hp : 0<p) (hz : 0<z) (hl : l⊆primeRows z)
    (hh : k<originQuadRest p b i t l) :
    ∃ j∈l,j≠i ∧ ∃ u,OriginQuadSource b t k (p*j) u := by
  have hv : ∃ j∈l.erase i,k<originQuadHit p b j t := by
    by_contra! he
    apply Nat.not_le_of_gt hh
    apply origin_value_bound
    · intro j hj
      exact origin_damped_pos (by decide) (Nat.mul_pos hp
        ((prime_rows_iff hz).mp (hl (Finset.mem_erase.mp hj).2)).1.1)
    exact he
  obtain ⟨j,hj,hd⟩ := hv
  obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
  exact ⟨j,hj',hne,origin_quad_source (Nat.mul_pos hp ((prime_rows_iff hz).mp (hl hj')).1.1) hd⟩

end A211384Rounding
#print axioms A211384Rounding.origin_quad_other
#print axioms A211384Rounding.OriginQuadSource.exclusive
