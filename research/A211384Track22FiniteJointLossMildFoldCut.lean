import A211384Track22FiniteJointLossMildFoldSecond

/-!
# Restricting the residual finite spacings
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_fold_cut (hs : r<s) (ht : s<t) (hu : t<u) (hv : u<v)
    (hr' : r=7 ∨ r=11 ∨ r=13 ∨ r=17 ∨ 19≤r)
    (hs' : s=11 ∨ s=13 ∨ s=17 ∨ s=19 ∨ s=23 ∨ 29≤s)
    (ht' : t=13 ∨ t=17 ∨ t=19 ∨ t=23 ∨ 29≤t)
    (hu' : u=17 ∨ u=19 ∨ u=23 ∨ u=29 ∨ 31≤u)
    (hv' : v=19 ∨ v=23 ∨ v=29 ∨ v=31 ∨ 37≤v) (ha : ¬29≤t)
    (hb : ¬(5*r≤2*v ∧ (11≤r ∨ 5*s≤3*u ∧ 10*s≤7*(u-1))))
    (hc : ¬(5*r≤2*u ∧ (11≤r ∨ 5*s≤3*v ∧ 10*s≤7*(v-1))))
    (hd : ¬(13≤s ∧ 21≤t ∧ 29≤u ∧ 31≤v ∧ 5*s≤4*u ∧ 5*t≤4*v)) :
    (r=7 ∧ s=11 ∧ t=13 ∧ u=17) ∨ (r=11 ∧ s=13 ∧ t=17 ∧ u=19 ∧ v=23) ∨
      r=13 ∧ s=17 ∧ t=19 ∧ 23≤u ∧ 29≤v := by
  have h₁ : t≤23 := by omega
  have h₂ : s≤19 := by omega
  have h₃ : 13≤t := by omega
  have h₄ : 17≤u := by omega
  have h₅ : 19≤v := by omega
  rcases hr' with rfl|rfl|rfl|rfl|h
  · left
    have h₆ : u<19 := by omega
    omega
  · right;left
    have h₆ : v<29 := by omega
    omega
  · right;right
    have h₆ : t<23 := by omega
    omega
  · exfalso
    have h₆ : 29≤u := by omega
    omega
  · omega

end A211384Rounding
#print axioms A211384Rounding.joint_fold_cut
