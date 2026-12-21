import A211384Track22FiniteJointLossMildFoldSmall

/-!
# Eliminating the support with eleven as second prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_fold_eleven_aux (h : Prior n) (hn : 5*x≤n)
    (dr : 11*r=x) (ds : 13*s=x) (dt : 17*t=x) (du : 19*u=x) (dv : 23*v=x) (hl : 2000≤v) :
    a (10*t)*a (10*u)*a (10*v)*a (2*x)≤a (5*x-1)^2*(a (2*r)*a (2*t)) := by
  have h₂ := h.span_cover (by decide : 0<2) (by decide : 0<21) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 2<3*(s)) (by linarith only [dr,ds,dt,du,dv,hl,hn] : 0<41*(u))
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 3*(s)≤2*(2*(t))) (by linarith only [dr,ds,dt,du,dv,hl,hn])
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 21*(3*(s))+2*21≤5*x) (by linarith only [dr,ds,dt,du,dv,hl,hn]) hn
  have h₃ := h.span_cover (by decide : 0<2) (by decide : 0<11) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 2<10*(v)) (by linarith only [dr,ds,dt,du,dv,hl,hn] : 0<2*x)
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 10*(v)≤2*(3*(s))) (by linarith only [dr,ds,dt,du,dv,hl,hn])
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 11*(10*(v))+2*11≤5*x) (by linarith only [dr,ds,dt,du,dv,hl,hn]) hn
  have h₄ := h.span_cover (by decide : 0<3) (by decide : 0<4) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 3<10*(u)) (by linarith only [dr,ds,dt,du,dv,hl,hn] : 0<10*(t))
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 10*(u)≤3*(2*(r))) (by linarith only [dr,ds,dt,du,dv,hl,hn])
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 4*(10*(u))+3*4≤41*(u)) (by linarith only [dr,ds,dt,du,dv,hl,hn]) (by linarith only [dr,ds,dt,du,dv,hl,hn])
  have h₅ := le_trans h₄ (Nat.mul_le_mul_right _ (term_mono
    (show 41*(u)-1≤41*(u) by exact Nat.sub_le _ _)))
  have h₆ := Nat.mul_le_mul h₂ (Nat.mul_le_mul h₃ h₅)
  have hp := Nat.mul_pos (positive (by linarith only [dr,ds,dt,du,dv,hl,hn] : 0<3*s)) (positive (by linarith only [dr,ds,dt,du,dv,hl,hn] : 0<41*u))
  apply Nat.le_of_mul_le_mul_right _ hp
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans h₆ (le_of_eq (by ring)))

theorem Prior.joint_fold_eleven (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hr : JointFoldRow x 11) (hs : JointFoldRow x 13) (ht : JointFoldRow x 17)
    (hu : JointFoldRow x 19) (hv : JointFoldRow x 23) :
    JointFoldPaid x 11 13 17 19 23 := by
  have dr := Nat.mul_div_cancel' hr.dvd
  have ds := Nat.mul_div_cancel' hs.dvd
  have dt := Nat.mul_div_cancel' ht.dvd
  have du := Nat.mul_div_cancel' hu.dvd
  have dv := Nat.mul_div_cancel' hv.dvd
  have hl := hv.high
  have h₁ := h.joint_fold_close hx hn hr hs (by decide) (by decide) (by decide) (by decide)
  have h₂ := h.joint_fold_eleven_aux hn dr ds dt du dv hl
  unfold JointFoldPaid jointFold jointFoldBase
  unfold jointFold jointFoldBase at h₁
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans (Nat.mul_le_mul h₁ h₂)
    (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_fold_eleven
