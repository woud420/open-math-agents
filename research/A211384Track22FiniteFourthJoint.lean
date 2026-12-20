import A211384Track22FiniteFourthGlobalDescent
import A211384Track22OriginFourthJoint

/-!
# One and the same earlier prime meets both size tests
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.root_joint (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hm : z^(4*b)≤a (Nat.sqrt z)) (ha : d=25344) :
    ∃ r∈z.primeFactors,r≠p ∧ r≤p^rootIndex p z ∧
      r^b<spanRisePart p z r ∧ z<spanRisePart p z r^(2*d) := by
  let k := rootIndex p z
  have hk : 2≤k := by unfold k rootIndex;omega
  let e := rungFront p z k
  let F := spanRisePart p z
  by_contra! hn
  let f := fun r=>if r^b<F r then F r else 1
  have ht : ∀ r∈e,f r^(2*d)≤z := by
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
    exact Finset.prod_le_prod' ht
  have hv := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p)
    (Nat.zero_lt_of_lt h.pair.right.large))
  have hh' : C^(4*d)≤a (Nat.sqrt z)^d := by
    have hl := h.before.root_scale h.base hv rfl rfl hj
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
  rw [Nat.mul_comm 4,Nat.pow_mul] at hm
  have hb := fourth_joint (by omega : 0<d) hm hh' hd
  have hu : RungEarly p z k D := by
    intro r hr hv hn
    exact (residual_spec (positive (Nat.mul_pos (by omega : 0<p) (tie_mass_div hr).1))).mp
      (Finset.dvd_prod_of_mem F (Finset.mem_filter.mpr ⟨hr,hv,hn⟩))
  have hD : 0<D := Finset.prod_pos (fun _ hr=>Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (positive (Nat.mul_pos (by omega : 0<p) (tie_mass_div (Finset.mem_filter.mp hr).1).1)))
  have hh' : (1*D)^k≤a (Nat.sqrt z)^(1*k-1) := by
    rw [Nat.one_mul,Nat.one_mul]
    apply le_trans _ (Nat.pow_le_pow_left hb _)
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right hD (by omega)
  have he := h.root_packet hz hs hf hh hp (by omega : 0<k) hu hD
    (u:=1) (c:=1) (by rw [Nat.pow_one,Nat.one_mul];exact h.root_free hz hs hf hh hp)
    (by omega) hh'
  rw [Nat.one_mul] at he
  have hh' : RungPanel z (p^k) (p^k) k := he
  exact Nat.not_le_of_gt (rootIndex_size hp) (hh'.size (by omega))

end A211384Rounding
#print axioms A211384Rounding.Peak.root_joint
