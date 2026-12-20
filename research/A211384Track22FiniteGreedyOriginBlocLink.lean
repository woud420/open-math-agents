import A211384Track22FiniteGreedyOriginBlocRoute

/-!
# Extracting a common prime power that survives a partition
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e : Finset Nat} {D C W : Nat → Nat}

theorem origin_bloc_choose (hd : 0<l.lcm D) (ht : IsPrime t) (hn : 0<n)
    (hv : t^n∣l.lcm D) : ∃ i∈l,t^n∣D i := by
  by_contra! he
  have hv' := ((prime_iff.mp ht).pow_dvd_iff_le_factorization hd.ne').mp hv
  have h₁ : ∀ i∈l,0<D i := fun _ hi=>Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hi) hd
  have h₂ := origin_value_bound (t:=t) (k:=n-1) h₁ (by
    intro i hi
    have := Nat.lt_of_not_ge (fun hh=>he i hi
      (((prime_iff.mp ht).pow_dvd_iff_le_factorization (h₁ i hi).ne').mpr hh))
    omega)
  omega

theorem origin_bloc_power (hx : 0<x) (hy : 0<y) (h : Nat.lcmUpto b*x<y) :
    ∃ t n,IsPrime t ∧ 0<n ∧ b<t^n ∧ t^n∣residual y x := by
  refine origin_prime (Nat.pos_of_dvd_of_pos (residual_dvd ..) hy) ?_
  intro hv
  exact Nat.not_le_of_gt h (Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos b) hx)
    ((residual_spec hy).mp hv))

theorem OriginLeast.bridge (h : OriginLeast D C W (Nat.lcmUpto b) l)
    (he : e⊆l) (he' : e.Nonempty) (hf : (l \ e).Nonempty)
    (hd : 0<l.lcm D) (hc : 0<l.lcm C) :
    ∃ i∈l \ e,∃ j∈e,∃ t n,IsPrime t ∧ 0<n ∧ b<t^n ∧
      t^n∣residual (Nat.gcd (C i) (C j)) (Nat.gcd ((l \ e).lcm D) (e.lcm D)) := by
  have hv := h.split he he' hf hd
  have hd' : 0<(l \ e).lcm D := Nat.pos_of_dvd_of_pos (Finset.lcm_dvd
    (fun _ h=>Finset.dvd_lcm (Finset.sdiff_subset h))) hd
  have h₁ : 0<(l \ e).lcm C := Nat.pos_of_dvd_of_pos (Finset.lcm_dvd
    (fun _ h=>Finset.dvd_lcm (Finset.sdiff_subset h))) hc
  have h₂ : 0<e.lcm C := Nat.pos_of_dvd_of_pos (Finset.lcm_dvd
    (fun _ h=>Finset.dvd_lcm (he h))) hc
  obtain ⟨t,n,ht,hn,hb,hh⟩ := origin_bloc_power (Nat.gcd_pos_of_pos_left _ hd')
    (Nat.gcd_pos_of_pos_left _ h₁) hv
  let v := Nat.gcd ((l \ e).lcm D) (e.lcm D)
  let u := Nat.gcd ((l \ e).lcm C) (e.lcm C)
  have hu := Nat.gcd_pos_of_pos_left (e.lcm C) h₁
  have hv' : 0<v := Nat.gcd_pos_of_pos_left _ hd'
  have h₃ := ((prime_iff.mp ht).pow_dvd_iff_le_factorization
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) hu).ne').mp hh
  rw [joint_value_residual hu hv'] at h₃
  have h₄ : t^(n+v.factorization t)∣u :=
    ((prime_iff.mp ht).pow_dvd_iff_le_factorization hu.ne').mpr (by omega)
  obtain ⟨i,hi,hix⟩ := origin_bloc_choose h₁ ht (Nat.add_pos_left hn _)
    (Nat.dvd_trans h₄ (Nat.gcd_dvd_left ..))
  obtain ⟨j,hj,hjx⟩ := origin_bloc_choose h₂ ht (Nat.add_pos_left hn _)
    (Nat.dvd_trans h₄ (Nat.gcd_dvd_right ..))
  have hg := Nat.gcd_pos_of_pos_left (C j) (Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hi) h₁)
  have hx := ((prime_iff.mp ht).pow_dvd_iff_le_factorization hg.ne').mp (Nat.dvd_gcd hix hjx)
  refine ⟨i,hi,j,hj,t,n,ht,hn,hb,?_⟩
  apply ((prime_iff.mp ht).pow_dvd_iff_le_factorization
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) hg).ne').mpr
  rw [joint_value_residual hg hv']
  exact Nat.le_sub_of_add_le hx

end A211384Rounding
#print axioms A211384Rounding.OriginLeast.bridge
