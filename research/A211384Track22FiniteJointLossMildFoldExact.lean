import A211384Track22FiniteJointLossMildFold23

/-!
# Five forces all six smallest odd primes above three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_fold_exact (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (o : JointOrbit z 5 r s t u v) : r=7 ∧ s=11 ∧ t=13 ∧ u=17 ∧ v=19 := by
  obtain ⟨x,hx⟩ := (joint_orbit_factor o.fp).dvd
  subst z
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<5*x)
  have hq := h.pair.right.large
  obtain ⟨hm,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  obtain ⟨hr,hs',ht,hu,hv⟩ := o.mild_fold_rows hx
  have hn : 5*x≤2*q*(5*x) := Nat.le_mul_of_pos_left _ (by omega)
  have h₁ : ¬JointFoldPaid x r s t u v := fun hp=>
    Nat.not_lt_of_ge (o.mild_fold_ready hx hm ha hp) (h.binary_odd_high (by omega) hs hf hh).2
  rcases h.joint_fold_small hz hs hf hh o with
    ⟨rfl,rfl,rfl,rfl,rfl|rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact False.elim (h₁ (h.before.joint_fold_23 hn hr hs' ht hu hv))
  exact False.elim (h₁ (h.before.joint_fold_eleven hx hn hr hs' ht hu hv))

theorem Peak.joint_fold_support (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (hd : 5∣z) :
    z.primeFactors={5,7,11,13,17,19} := by
  obtain ⟨p,r,s,t,u,v,o⟩ := h.joint_orbit hz hs hf hh ho hc
  have hm := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),hd,by omega⟩
  rw [o.hset] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  have h₀ := o.hl
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  obtain rfl : p=5 := by omega
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h.joint_fold_exact hz hs hf hh o
  exact o.hset

theorem Peak.joint_fold_descent (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (hd : 5∣z)
    (he : z.primeFactors≠{5,7,11,13,17,19}) (hn : ¬Nat.Prime z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hn fun hf=>he (h.joint_fold_support hz hs hf hh ho hc hd)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_fold_exact
#print axioms A211384Rounding.Peak.joint_fold_support
#print axioms A211384Rounding.Peak.joint_fold_descent
