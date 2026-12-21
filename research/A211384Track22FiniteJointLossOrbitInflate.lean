import A211384Track22FiniteJointLossOrbitClose

/-!
# Raising the near powers to a prescribed interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_orbit_inflate (hx : 0<x) (hy : x<y) (hm : 100*y≤101*x) :
    ∃ i, 0< i ∧ 31*x^i<25*y^i ∧ 200*y^i<251*x^i := by
  have ha : ∀ j, (x+j)*x^j≤x*y^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ,Nat.pow_succ,Nat.add_succ,←Nat.mul_assoc,←Nat.mul_assoc]
      apply le_trans _ (Nat.mul_le_mul_right y ih)
      apply le_trans _ (Nat.mul_le_mul_left _ (by omega : x+1≤y))
      rw [Nat.mul_right_comm (x+j+1),Nat.mul_right_comm (x+j),Nat.succ_mul,Nat.mul_succ]
      exact Nat.mul_le_mul_right _ (by omega)
  have hb : ∃ j, 31*x^j<25*y^j := by
    refine ⟨x,?_⟩
    apply Nat.lt_of_mul_lt_mul_left (a:=x)
    have hc := Nat.mul_le_mul_left 25 (ha x)
    rw [Nat.mul_left_comm 25 x] at hc
    apply lt_of_lt_of_le _ hc
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hx)
  have ht := Nat.find_spec hb
  have hi : 0<Nat.find hb := by
    by_contra! hu
    rw [show Nat.find hb=0 by omega] at ht
    simp at ht
  refine ⟨Nat.find hb,hi,ht,?_⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hh := Nat.le_of_not_gt (Nat.find_min hb (by omega : j<Nat.find hb))
  rw [hj]
  change 200*y^(j+1)<251*x^(j+1)
  have hu := Nat.mul_le_mul hh hm
  have hv := Nat.pow_pos (n:=j+1) hx
  rw [show 25*y^j*(100*y)=2500*y^(j+1) by ring,show 31*x^j*(101*x)=3131*x^(j+1) by ring] at hu
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_orbit_inflate
