import A211384Track22FiniteReturnRoots

/-!
# An exceptional factor forced by the quotient alone, at arbitrary slot count and arbitrary support
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.return_joint (h : Prior n) (hz : 27≤z) (hv : z≤n)
    (hs : ¬Nat.Prime z) (hl : IsPrime p) (hp : 3≤p)
    (ht : a (p*z)=modulus (p*z)) (hx : a (z-1)<c*Q p z)
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hm : (c*z^b)^4≤a (Nat.sqrt z)) (ha : d=25344) :
    ∃ r∈z.primeFactors,r≠p ∧ r≤p^rootIndex p z ∧
      r^b<spanRisePart p z r ∧ z<spanRisePart p z r^(2*d) := by
  let k := rootIndex p z
  have hk : 2≤k := by unfold k rootIndex;omega
  let e := rungFront p z k
  let F := spanRisePart p z
  by_contra! hn
  let f := fun r=>if r^b<F r then F r else 1
  have ht₁ : ∀ r∈e,f r^(2*d)≤z := by
    intro r hr
    obtain ⟨hr,hv,hh⟩ := Finset.mem_filter.mp hr
    unfold f
    split
    · exact hn r hr hh hv (by assumption)
    rw [Nat.one_pow]
    omega
  let C := ∏ r∈e,f r
  let D := ∏ r∈e,F r
  have hc : C^(2*d)≤z^e.card := by
    unfold C
    rw [←Finset.prod_pow,←Finset.prod_const]
    exact Finset.prod_le_prod' ht₁
  have hh' : C^(4*d)≤a (Nat.sqrt z)^d := by
    have hl := h.root_scale (by omega : 1<z) hv rfl rfl hj
      (Finset.card_le_card (show e⊆z.primeFactors from Finset.filter_subset _ _)) ha
    rw [Nat.mul_comm 2,Nat.pow_mul] at hl
    rw [show 4*d=2*d*2 by omega,Nat.pow_mul]
    exact le_trans (Nat.pow_le_pow_left hc _) hl
  have hd : D≤z^b*C := by
    have hh : D≤∏ r∈e,r^b*f r := by
      apply Finset.prod_le_prod'
      intro r hr
      have hr' := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1).1.pos
      unfold f
      split
      · exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hr')
      rw [Nat.mul_one]
      omega
    rw [Finset.prod_mul_distrib,Finset.prod_pow] at hh
    exact le_trans hh (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.le_of_dvd (by omega : 0<z) (Nat.dvd_trans
        (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
        (Nat.prod_primeFactors_dvd z))) _))
  have hb := fourth_joint (by omega : 0<d) hm hh' (Nat.le_trans (Nat.mul_le_mul_left c hd)
    (Nat.le_of_eq (Nat.mul_assoc c (z^b) C).symm))
  have hu : RungEarly p z k D := by
    intro r hr hv hn
    exact (residual_spec (positive (Nat.mul_pos (by omega : 0<p) (tie_mass_div hr).1))).mp
      (Finset.dvd_prod_of_mem F (Finset.mem_filter.mpr ⟨hr,hv,hn⟩))
  have hD : 0<D := Finset.prod_pos (fun _ hr=>Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (positive (Nat.mul_pos (by omega : 0<p) (tie_mass_div (Finset.mem_filter.mp hr).1).1)))

  exact Nat.not_lt_of_ge hb (h.return_cost hl hz hv hs hp hk (rootIndex_size hp)
    ht hx hu hD)

theorem return_joint_uniform (b c d : Nat) (hd : d=25344) :
    ∃ w, ∀ n p z, Prior n → w≤z → z≤n → ¬Nat.Prime z → IsPrime p → 3≤p →
      a (p*z)=modulus (p*z) → a (z-1)<c*Q p z →
      ∃ r∈z.primeFactors,r≠p ∧ r≤p^rootIndex p z ∧
        r^b<spanRisePart p z r ∧ z<spanRisePart p z r^(2*d) := by
  obtain ⟨w,hw⟩ := slot_root_power (c^4) (b*4)
  let e := 2^(2^11)
  refine ⟨max (w+27) (e*e),?_⟩
  intro n p z h hz hv hs hl hp ht hx
  have hu := Nat.le_sqrt.mpr (show e*e≤z by omega)
  have hg : 2^11≤Nat.log 2 (Nat.sqrt z) := Nat.le_log_of_pow_le (by decide) hu
  have hj : 11≤Nat.log 2 (Nat.log 2 (Nat.sqrt z)) := Nat.le_log_of_pow_le (by decide) hg
  exact h.return_joint (by omega) hv hs hl hp ht hx (by omega) (b:=b)
    (by rw [Nat.mul_pow,←Nat.pow_mul];have := hw n z h (by omega) hv;omega) hd

end A211384Rounding
#print axioms A211384Rounding.Prior.return_joint
#print axioms A211384Rounding.return_joint_uniform
