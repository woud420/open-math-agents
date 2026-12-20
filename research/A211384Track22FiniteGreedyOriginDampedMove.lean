import A211384Track22FiniteGreedyOriginDampedLift

/-!
# One lifted multiplier on a side of each cut
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {B : Nat} {l : Finset Nat}

theorem origin_upper_peak (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z) (hb : 0<B)
    (hi : CornerIndex z i) (hl : (originDamped p z B i).factorization t≤k)
    (hh : k<(originUpperDamped p q z B i).factorization t) :
    ∃ u,0<u ∧ u∣i ∧ k<(originUpperScaled p q z B u).factorization t ∧
      B.factorization t<(multiplier (q*p*u)).factorization t ∧
      B.factorization t<(residual (Q q (p*u)) (Q q z)).factorization t := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hv : ∃ u,u∣i ∧ k<(originUpperScaled p q z B u).factorization t := by
    by_contra! he
    apply Nat.not_le_of_gt hh
    apply origin_value_bound
    · intro j hj
      have hd := (Nat.mem_divisors.mp hj).1
      exact Nat.pos_of_dvd_of_pos (residual_dvd ..)
        (origin_upper_active hp' hq' hz (Nat.pos_of_dvd_of_pos hd hi.1) (Nat.dvd_trans hd hi.2.2))
    exact fun _ hj=>he _ (Nat.mem_divisors.mp hj).1
  obtain ⟨u,⟨hd,hw⟩,hu⟩ := least_of_exists hv
  have hu' := Nat.pos_of_dvd_of_pos hd hi.1
  have hd' := Nat.dvd_trans hd hi.2.2
  have hs : (originScaled p z B u).factorization t≤k :=
    le_trans (joint_value_dvd (origin_scaled_pos hp' hu') (origin_damped_pos hp' hi.1)
      (Finset.dvd_lcm (f:=originScaled p z B) (Nat.mem_divisors.mpr ⟨hd,hi.1.ne'⟩)) t) hl
  refine ⟨u,hu',hd,hw,origin_upper_step hp hq hz hb hu' hd' ?_ hs hw,?_⟩
  · exact fun j _ hj hj'=>Nat.le_of_not_lt (fun h=>hu j hj ⟨Nat.dvd_trans hj' hd,h⟩)
  have ht := Nat.mul_pos hp' hu'
  have hx := positive ht
  have h₀ := q_pos hq' ht
  have h₁ := q_pos hq' hz
  rw [origin_scaled_value hp' hu' hz hb] at hs
  rw [origin_upper_scaled_value hp' hq' hz hb hu' hd',Nat.mul_assoc q p,
    ←quot q (p*u),←quot q z,origin_value_mul h₀ hx,origin_value_mul h₁ (positive hz),
    show (u.log2+2)*B.factorization t=(u.log2+1)*B.factorization t+B.factorization t by ring] at hw
  rw [joint_value_residual h₀ h₁]
  omega

theorem origin_damped_cut (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hi : CornerIndex z i) (ht : IsPrime t)
    (hh : (originDamped p z (Nat.lcmUpto b) i).factorization t <
      (originUpperDamped p q z (Nat.lcmUpto b) i).factorization t) :
    ∃ u n,0<u ∧ u∣i ∧ 0<n ∧ b<t^n ∧ t^n∣multiplier (q*p*u) ∧
      t^n∣residual (Q q (p*u)) (Q q z) ∧ t^n∣cofaceAsk q p z u := by
  have hb := Nat.lcmUpto_pos b
  obtain ⟨u,hu,hd,h₁,h₂,h₃⟩ := origin_upper_peak hp hq hz hb hi (Nat.le_refl _) hh
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hx := Nat.mul_pos hp' hu
  have hv := origin_upper_active hp' hq' hz hu (Nat.dvd_trans hd hi.2.2)
  let n := (Nat.lcmUpto b).factorization t+1
  have hk : 0<n := Nat.succ_pos _
  have hw : ¬t^n∣Nat.lcmUpto b := by
    rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization hb.ne'];exact Nat.not_succ_le_self _
  refine ⟨u,n,hu,hd,hk,Nat.lt_of_not_ge (fun h=>hw (tie_lcm_dvd
    (Nat.pow_pos (Nat.zero_lt_of_lt ht.large)) h)),
    ((prime_iff.mp ht).pow_dvd_iff_le_factorization
      (mul_pos_of_step (Nat.mul_pos (Nat.mul_pos hq' hp') hu)).ne').mpr h₂,
    ((prime_iff.mp ht).pow_dvd_iff_le_factorization
      (Nat.pos_of_dvd_of_pos (residual_dvd ..) (q_pos hq' hx)).ne').mpr h₃,?_⟩
  rw [originUpperScaled,joint_value_residual hv (Nat.pow_pos hb),
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h₁
  have := Nat.le_mul_of_pos_left ((Nat.lcmUpto b).factorization t)
    (by omega : 0<u.log2+2)
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization hv.ne']
  dsimp [n]
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_damped_cut
