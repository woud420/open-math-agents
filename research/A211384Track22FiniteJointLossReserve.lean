import A211384Track22FiniteJointLossPlaces

/-!
# Top multiplier, earlier rise or every exchanged denominator carries a large common divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointLocation.divides {o : Nat}
    (h : JointLocation p q z k b w c u v t (d.factorization t) o) :
    jointQuart d t∣(if o=0 then multiplier (p*q*z) else lossDiv p q z) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hh⟩ := h
  unfold jointQuart
  match o with
  | 0 => exact hh
  | 1 => exact Nat.dvd_trans (Nat.pow_dvd_pow t (by omega)) hh.1
  | o+2 => exact Nat.dvd_trans (Nat.pow_dvd_pow t (by omega)) hh.1

theorem joint_quart_power {m d : Nat} (h : d<(m^4)^192) (he : x=4*192) : d<m^x := by
  rw [he,Nat.pow_mul]
  exact h

theorem JointMass.places (h : JointMass p q z k b w c u v d)
    (hp : Peak p q z) (hs : SmallFour z) (hh : a (z-1)<d^64) :
    JointPlaces p q z k b w c u v d := by
  have hn : 0<p*q*z := Nat.mul_pos (Nat.mul_pos (Nat.zero_lt_of_lt hp.pair.left.large)
    (Nat.zero_lt_of_lt hp.pair.right.large)) (Nat.zero_lt_of_lt hp.base)
  have he : ∀ t∈d.primeFactors,∃ o, o≤2 ∧
      JointLocation p q z k b w c u v t (d.factorization t) o :=
    fun _ ht=>((h.2.2 _ ht).shift hp hs).location
  rw [Nat.prod_primeFactors_pow_factorization h.1.ne'] at hh
  obtain ⟨o,ho,l,hl,ha,hb⟩ := joint_large_subset he hh
  have hu : (∏ t∈l,t^d.factorization t)≤(∏ t∈l,jointQuart d t)^4 := by
    rw [←Finset.prod_pow]
    exact Finset.prod_le_prod' fun _ ht=>joint_large_quarter (Nat.mem_primeFactors.mp
      (hl ht)).1.pos (h.2.2 _ (hl ht)).pos
  refine ⟨h,o,ho,l,hl,ha,?_,joint_quart_product hl h.1,
    joint_quart_same hl ?_ (fun t ht=>(ha t ht).divides)⟩
  · have hv := lt_of_lt_of_le hb (Nat.pow_le_pow_left hu _)
    exact joint_quart_power hv (by decide)
  split
  · exact mul_pos_of_step hn
  exact loss_pos (Nat.zero_lt_of_lt hp.pair.left.large) (Nat.zero_lt_of_lt hp.base)

theorem joint_places_uniform (k d u m : Nat) (hk : 0<k) :
    ∃ w, ∀ p q z c, Peak p q z → w≤z → 2*p+1≤2^k →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → 0<c → c≤d*z^m →
      ∃ r, JointPlaces p q z k (jointMain z k) (jointOther z) c u 405504 r := by
  obtain ⟨w,hw⟩ := joint_massive_uniform k d u m hk
  refine ⟨w+27,?_⟩
  intro p q z c h hz hp hs hf hh hc ht
  obtain ⟨r,hr,hm⟩ := hw _ _ _ _ h (by omega) hp hs hf hh hc ht
  exact ⟨r,hr.places h (h.high_slot (by omega) hs hf hh).2.1 hm⟩

end A211384Rounding
#print axioms A211384Rounding.JointLocation.divides
#print axioms A211384Rounding.JointMass.places
#print axioms A211384Rounding.joint_places_uniform
