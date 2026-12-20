import A211384Track22FiniteGreedyOriginPanelDamped

/-!
# Every private shifted factor comes from an earlier exclusive multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_leaf_witness (hq : 0<q) (hz : 0<z)
    (hl : l⊆primeRows z) (hi : i∈l) (ht : IsPrime t)
    (hh : t∣originDelta (originLeafD q b) l i) :
    ∃ u n,0<u ∧ u∣q*i ∧ (∀ j∈l,j≠i → ¬u∣q*j) ∧ 0<n ∧ b<t^n ∧
      t^n∣multiplier u ∧ t^n∣a u := by
  let B := Nat.lcmUpto b
  let v := (l.erase i).lcm (originLeafD q b)
  have hi' := ((prime_rows_iff hz).mp (hl hi)).1
  have hx := Nat.mul_pos hq hi'.1
  have hb : 0<B := Nat.lcmUpto_pos b
  have hd := origin_damped_pos (B:=B) (z:=1) (by decide : 0<1) hx
  have hv : 0<v := origin_leaf_positive hq hz (Finset.Subset.trans (Finset.erase_subset ..) hl) b
  have hh' : t∣residual (originDamped 1 1 B (q*i)) v := hh
  have he := ((prime_iff.mp ht).dvd_iff_one_le_factorization
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) hd).ne').mp hh'
  rw [joint_value_residual hd hv] at he
  obtain ⟨u,hu,hu',hs,hm⟩ := origin_scaled_witness (by decide : 0<1) hx
    (show v.factorization t<(originDamped 1 1 B (q*i)).factorization t by omega)
  have hw := origin_leaf_step hu hb hm hs
  obtain ⟨n,hn,hd₀,hd₁⟩ := origin_above_prime hb ht (mul_pos_of_step hu) hw
  refine ⟨u,n,hu,hu',?_,hn,Nat.lt_of_not_ge (fun h=>hd₁
    (tie_lcm_dvd (Nat.pow_pos (Nat.zero_lt_of_lt ht.large)) h)),hd₀,?_⟩
  · intro j hj hne hd'
    have hj' := ((prime_rows_iff hz).mp (hl hj)).1
    have h₁ : originScaled 1 1 B u∣originLeafD q b j :=
      Finset.dvd_lcm (f:=originScaled 1 1 B) (Nat.mem_divisors.mpr ⟨hd',(Nat.mul_pos hq hj'.1).ne'⟩)
    have h₂ : originLeafD q b j∣v := Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hne,hj⟩)
    exact Nat.not_le_of_gt hs (joint_value_dvd (origin_scaled_pos (by decide) hu)
      hv (Nat.dvd_trans h₁ h₂) t)
  rw [←multiplier_eq hu]
  exact Nat.dvd_mul_right_of_dvd hd₀ _

end A211384Rounding
#print axioms A211384Rounding.origin_leaf_witness
