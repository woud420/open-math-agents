import A211384Track22FiniteGreedyOriginDampedStep

/-!
# Every prime in every private factor has a large exclusive greedy source
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {B : Nat}

theorem origin_scaled_witness (hp : 0<p) (hi : 0< i)
    (he : k<(originDamped p z B i).factorization t) :
    ∃ u, 0<u ∧ u∣i ∧ k<(originScaled p z B u).factorization t ∧
      ∀ j,0<j → j<u → j∣u → (originScaled p z B j).factorization t≤k := by
  have hv : ∃ u,u∣i ∧ k<(originScaled p z B u).factorization t := by
    by_contra! hh
    apply Nat.not_le_of_gt he
    apply origin_value_bound
    · exact fun _ hj=>origin_scaled_pos hp (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hj).1 hi)
    exact fun _ hj=>hh _ (Nat.mem_divisors.mp hj).1
  obtain ⟨u,⟨hd,hw⟩,hu⟩ := least_of_exists hv
  exact ⟨u,Nat.pos_of_dvd_of_pos hd hi,hd,hw,fun j _ hl hj=>Nat.le_of_not_lt
    (fun h=>hu j hl ⟨Nat.dvd_trans hj hd,h⟩)⟩

theorem origin_delta_witness (hp : IsPrime p) (hz : 0<z)
    (hl : l⊆primeRows z) (hi : i∈l) (ht : IsPrime t)
    (hh : t∣originDelta (originDamped p z (Nat.lcmUpto b)) l i) :
    ∃ u n,0<u ∧ u∣i ∧ (∀ j∈l,j≠i → ¬u∣j) ∧ 0<n ∧ b<t^n ∧
      t^n∣multiplier (p*u) ∧ t^n∣cofaceFree p z u := by
  let B := Nat.lcmUpto b
  let v := (l.erase i).lcm (originDamped p z B)
  have hp' := Nat.zero_lt_of_lt hp.large
  have hi' := ((prime_rows_iff hz).mp (hl hi)).1
  have hb : 0<B := Nat.lcmUpto_pos b
  have hd := origin_damped_pos (B:=B) (z:=z) hp' hi'.1
  have hv : 0<v := (origin_damped_all hp' hz (Finset.Subset.trans (Finset.erase_subset ..) hl) B).1
  have hx : t∣residual (originDamped p z B i) v := hh
  have he := ((prime_iff.mp ht).dvd_iff_one_le_factorization
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) hd).ne').mp hx
  rw [joint_value_residual hd hv] at he
  obtain ⟨u,hu,hu',hs,hm⟩ := origin_scaled_witness hp' hi'.1
    (show v.factorization t<(originDamped p z B i).factorization t by omega)
  have hw := origin_scaled_step hp hz hb hu (Nat.dvd_trans hu' hi'.2.2) hm hs
  let n := B.factorization t+1
  have hn : 0<n := Nat.succ_pos _
  have hd₀ : t^n∣multiplier (p*u) :=
    ((prime_iff.mp ht).pow_dvd_iff_le_factorization (mul_pos_of_step (Nat.mul_pos hp' hu)).ne').mpr hw
  have hd₁ : ¬t^n∣B := by
    rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization hb.ne'];exact Nat.not_succ_le_self _
  refine ⟨u,n,hu,hu',?_,hn,Nat.lt_of_not_ge (fun h=>hd₁
    (tie_lcm_dvd (Nat.pow_pos (Nat.zero_lt_of_lt ht.large)) h)),hd₀,?_⟩
  · intro j hj hne hd'
    have hj' := ((prime_rows_iff hz).mp (hl hj)).1
    have h₁ : originScaled p z B u∣originDamped p z B j :=
      Finset.dvd_lcm (f:=originScaled p z B) (Nat.mem_divisors.mpr ⟨hd',hj'.1.ne'⟩)
    have h₂ : originDamped p z B j∣v := Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hne,hj⟩)
    exact Nat.not_le_of_gt hs (joint_value_dvd (origin_scaled_pos hp' hu)
      hv (Nat.dvd_trans h₁ h₂) t)
  rw [originScaled,joint_value_residual (coface_free_pos hp' hu) (Nat.pow_pos hb),
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hs
  have h₂ : B.factorization t≤(u.log2+1)*B.factorization t :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  apply ((prime_iff.mp ht).pow_dvd_iff_le_factorization (coface_free_pos hp' hu).ne').mpr
  dsimp [n]
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_delta_witness
