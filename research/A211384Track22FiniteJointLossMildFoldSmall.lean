import A211384Track22FiniteJointLossMildFoldProd

/-!
# Only three possible supports when the least prime is five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_fold_small (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (o : JointOrbit z 5 r s t u v) : JointFoldSmall r s t u v := by
  obtain ⟨x,hx⟩ := (joint_orbit_factor o.fp).dvd
  subst z
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<5*x)
  have hb := (h.joint_orbit_full hz hs hf hh o).2.2
  have hq := h.pair.right.large
  obtain ⟨hm,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  obtain ⟨hr,hs',ht,hu,hv⟩ := o.mild_fold_rows hx
  rcases o.mild_fold_cases with he|he
  · exact he
  have h₁ := o.mild_fold_total h.before hx (Nat.le_mul_of_pos_left _ (by omega))
    hr hs' ht hu hv he (by omega)
  exact False.elim (Nat.not_lt_of_ge (o.mild_fold_ready hx hm ha h₁)
    (h.binary_odd_high (by omega) hs hf hh).2)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_fold_small
