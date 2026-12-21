import A211384Track22FiniteJointLossMildFoldEleven

/-!
# The support ending at 23 with seven as second prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_fold_23_aux (h : Prior n) (hn : 5*x≤n)
    (dr : 7*r=x) (ds : 11*s=x) (dt : 13*t=x) (du : 17*u=x) (dv : 23*v=x) (hl : 2000≤v) :
    a (10*r)*a (10*s)*a (10*t)*a (10*u)*a (10*v)*a (2*x)≤
      a (5*x-1)^3*(a (2*r)*a (2*s)*a (2*t)) := by
  have h₁ := h.span_cover (by decide : 0<2) (by decide : 0<3) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 2<5*u) (by linarith only [dr,ds,dt,du,dv,hl,hn] : 0<10*v)
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 5*u≤2*(2*t)) (by linarith only [dr,ds,dt,du,dv,hl,hn])
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 3*(5*u)+2*3≤10*s) (by linarith only [dr,ds,dt,du,dv,hl,hn]) (by linarith only [dr,ds,dt,du,dv,hl,hn])
  have h₂ := h.span_cover (by decide : 0<2) (by decide : 0<7) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 2<10*u) (by linarith only [dr,ds,dt,du,dv,hl,hn] : 0<2*x)
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 10*u≤2*(5*u)) (by linarith only [dr,ds,dt,du,dv,hl,hn])
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 7*(10*u)+2*7≤5*x) (by linarith only [dr,ds,dt,du,dv,hl,hn]) hn
  have h₃ := h.span_cover (by decide : 0<3) (by decide : 0<6) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 3<10*t) (by linarith only [dr,ds,dt,du,dv,hl,hn] : 0<10*r)
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 10*t≤3*(2*r)) (by linarith only [dr,ds,dt,du,dv,hl,hn])
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 6*(10*t)+3*6≤5*x) (by linarith only [dr,ds,dt,du,dv,hl,hn]) hn
  have h₄ := h.span_cover (by decide : 0<5) (by decide : 0<5) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 5<10*s) (by linarith only [dr,ds,dt,du,dv,hl,hn] : 0<10*s)
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 10*s≤5*(2*s)) (by linarith only [dr,ds,dt,du,dv,hl,hn])
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 5*(10*s)+5*5≤5*x) (by linarith only [dr,ds,dt,du,dv,hl,hn]) hn
  have h₅ := le_trans h₁ (Nat.mul_le_mul_right _ (term_mono (show 10*s-1≤10*s from Nat.sub_le _ _)))
  have h₆ := Nat.mul_le_mul (Nat.mul_le_mul h₅ h₂) (Nat.mul_le_mul h₃ h₄)
  have hp := Nat.mul_pos (positive (by linarith only [dr,ds,dt,du,dv,hl,hn] : 0<10*s)) (positive (by linarith only [dr,ds,dt,du,dv,hl,hn] : 0<5*u))
  apply Nat.le_of_mul_le_mul_right _ hp
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans h₆ (le_of_eq (by ring)))

theorem Prior.joint_fold_23 (h : Prior n) (hn : 5*x≤n)
    (hr : JointFoldRow x 7) (hs : JointFoldRow x 11) (ht : JointFoldRow x 13)
    (hu : JointFoldRow x 17) (hv : JointFoldRow x 23) :
    JointFoldPaid x 7 11 13 17 23 :=
  h.joint_fold_23_aux hn (Nat.mul_div_cancel' hr.dvd) (Nat.mul_div_cancel' hs.dvd)
    (Nat.mul_div_cancel' ht.dvd) (Nat.mul_div_cancel' hu.dvd) (Nat.mul_div_cancel' hv.dvd) hv.high

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_fold_23
