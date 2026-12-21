import A211384Track22FiniteJointLossMildFoldCut

/-!
# The possible relative spacings of six prime divisors above five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointFoldCase (r s t u v : Nat) :=
   (5*r≤2*v ∧ (11≤r ∨ 5*s≤3*u ∧ 10*s≤7*(u-1))) ∨
   (5*r≤2*u ∧ (11≤r ∨ 5*s≤3*v ∧ 10*s≤7*(v-1))) ∨
   (29≤t ∧ 13≤s ∧ 5*s≤4*v) ∨
   29≤s ∧ 37≤v ∨
   (r=7 ∧ s=11 ∧ t=13 ∧ 17≤u ∧ 29≤v) ∨
   (r=13 ∧ s=17 ∧ t=19 ∧ 23≤u ∧ 29≤v) ∨
   13≤s ∧ 21≤t ∧ 29≤u ∧ 31≤v ∧ 5*s≤4*u ∧ 5*t≤4*v

def JointFoldSmall (r s t u v : Nat) :=
   (r=7 ∧ s=11 ∧ t=13 ∧ u=17 ∧ (v=19 ∨ v=23)) ∨
   (r=11 ∧ s=13 ∧ t=17 ∧ u=19 ∧ v=23)

set_option maxHeartbeats 1200000 in
theorem JointOrbit.mild_fold_cases (o : JointOrbit (5*x) 5 r s t u v) :
    JointFoldSmall r s t u v ∨ JointFoldCase r s t u v := by
  have hr := o.hr
  have hs := o.hs
  have ht := o.ht
  have hu := o.hu
  have hv := o.hv
  have pr := joint_orbit_primes (joint_orbit_factor o.fr).prime (by omega)
  have ps := joint_orbit_primes (joint_orbit_factor o.fs).prime (by omega)
  have pt := joint_orbit_primes (joint_orbit_factor o.ft).prime (by omega)
  have pu := joint_orbit_primes (joint_orbit_factor o.fu).prime (by omega)
  have pv := joint_orbit_primes (joint_orbit_factor o.fv).prime (by omega)
  have h₀ := o.mild5_line
  have hv' : v=19 ∨ v=23 ∨ v=29 ∨ v=31 ∨ 37≤v := by rcases h₀ with h|h|h|h|h|h <;> omega
  have hu' : u=17 ∨ u=19 ∨ u=23 ∨ u=29 ∨ 31≤u := by rcases h₀ with h|h|h|h|h|h <;> omega
  have ht' : t=13 ∨ t=17 ∨ t=19 ∨ t=23 ∨ 29≤t := by omega
  have hs' : s=11 ∨ s=13 ∨ s=17 ∨ s=19 ∨ s=23 ∨ 29≤s := by omega
  have hr' : r=7 ∨ r=11 ∨ r=13 ∨ r=17 ∨ 19≤r := by omega
  clear pr ps pt pu pv h₀
  by_cases ha : 29≤t
  · right
    by_cases hb : 29≤s
    · exact Or.inr (Or.inr (Or.inr (.inl ⟨hb,by omega⟩)))
    by_cases hc : 13≤s
    · exact Or.inr (Or.inr (.inl ⟨ha,hc,by omega⟩))
    exact .inl ⟨by omega,.inr ⟨by omega,by omega⟩⟩
  by_cases hb : 5*r≤2*v ∧ (11≤r ∨ 5*s≤3*u ∧ 10*s≤7*(u-1))
  · exact .inr (.inl hb)
  by_cases hc : 5*r≤2*u ∧ (11≤r ∨ 5*s≤3*v ∧ 10*s≤7*(v-1))
  · exact .inr (.inr (.inl hc))
  by_cases hd : 13≤s ∧ 21≤t ∧ 29≤u ∧ 31≤v ∧ 5*s≤4*u ∧ 5*t≤4*v
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr hd))))))
  have h₁ := joint_fold_cut hs ht hu hv hr' hs' ht' hu' hv' ha hb hc hd
  rcases h₁ with he|he|he
  · by_cases hk : 29≤v
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨he.1,he.2.1,he.2.2.1,by omega,hk⟩)))))
    exact .inl (.inl ⟨he.1,he.2.1,he.2.2.1,he.2.2.2,by omega⟩)
  · exact .inl (.inr he)
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inl he))))))

end A211384Rounding
#print axioms A211384Rounding.JointOrbit.mild_fold_cases
