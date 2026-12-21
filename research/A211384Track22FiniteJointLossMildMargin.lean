import A211384Track22FiniteJointLossMildJumpLarge

/-!
# Enlarging the residual factor to seven seventeenths
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_margin_left (h : Prior n) (hn : 5*x≤n)
    (dr : 7*r=x) (ds : 11*s=x) (dt : 13*t=x) (du : 17*u=x) (dv : 19*v=x) (hl : 2000≤v)
    (hd : 17*d≤7*(5*x)) (hd' : 0<d) :
    a (10*v)^2*a (2*x)^2*a (10*u)*a d*a (10*r)≤a (5*x-1)^4*(a (2*t)*a (2*s)*a (2*r)) := by
  have hh0 := h.span_cover (by decide : 0<2) (by decide : 0<13) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'] : 2<5*u) (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'] : 0<2*x)
    (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'] : 5*u≤2*(2*t)) (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'])
    (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'] : 13*(5*u)+2*13≤5*x) (by linarith only [dr,ds,dt,du,dv,hl,hd,hd']) hn
  have hh1 := h.span_cover (by decide : 0<3) (by decide : 0<9) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'] : 3<10*v) (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'] : 0<10*r)
    (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'] : 10*v≤3*(2*s)) (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'])
    (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'] : 9*(10*v)+3*9≤5*x) (by linarith only [dr,ds,dt,du,dv,hl,hd,hd']) hn
  have hh2 := h.span_cover (by decide : 0<2) (by decide : 0<7) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'] : 2<10*v) (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'] : 0<2*x)
    (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'] : 10*v≤2*(2*r)) (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'])
    (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'] : 7*(10*v)+2*7≤5*x) (by linarith only [dr,ds,dt,du,dv,hl,hd,hd']) hn
  have hh3 := h.span_cover (by decide : 0<2) (by decide : 0<7) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'] : 2<10*u) (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'] : 0<d)
    (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'] : 10*u≤2*(5*u)) (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'])
    (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'] : 7*(10*u)+2*7≤5*x) (by linarith only [dr,ds,dt,du,dv,hl,hd,hd']) hn
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul hh0 hh1) (Nat.mul_le_mul hh2 hh3)
  apply Nat.le_of_mul_le_mul_right _ (positive (by linarith only [dr,ds,dt,du,dv,hl,hd,hd'] : 0<5*u))
  exact le_trans (le_of_eq (by ring)) (le_trans h₁ (le_of_eq (by ring)))


theorem Prior.joint_margin_mul (h : Prior n) (hn : 5*x≤n)
    (dr : 7*r=x) (ds : 11*s=x) (dt : 13*t=x) (du : 17*u=x) (dv : 19*v=x) (hl : 2000≤v)
    (hd : 17*d≤7*(5*x)) (hd' : 0<d) :
    (a (10*r)*a (10*s)*a (10*t)*a (10*u)*a (10*v)*a (2*x))^3*a d≤
      a (5*x-1)^10*(a (2*r)*a (2*s)*a (2*t))^3 := by
  have h₁ := Nat.mul_le_mul (h.joint_margin_left hn dr ds dt du dv hl hd hd')
    (Nat.mul_le_mul (h.joint_bump_left hn dr ds dt du dv hl)
    (h.joint_bump_right hn dr ds dt du dv hl))
  exact le_trans (le_of_eq (by ring)) (le_trans h₁ (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_margin_mul
