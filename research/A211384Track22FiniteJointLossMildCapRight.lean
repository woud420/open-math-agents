import A211384Track22FiniteJointLossMildCap

/-!
# Seven predecessor terms cover the square and a lower third
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_cap_right (h : Prior n) (hn : 5*x≤n)
    (dr : 7*r=x) (ds : 11*s=x) (dt : 13*t=x) (du : 17*u=x) (dv : 19*v=x) (hl : 2000≤v) :
    a (10*t)^2*a (10*s)^2*a (10*r)*a (10*u)≤a (5*x-1)^3*(a (2*t)*a (2*s)*a (2*r)) := by
  have hh0 := h.span_cover (by decide : 0<5) (by decide : 0<5) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl] : 5<10*t) (by linarith only [dr,ds,dt,du,dv,hl] : 0<10*t)
    (by linarith only [dr,ds,dt,du,dv,hl] : 10*t≤5*(2*t)) (by linarith only [dr,ds,dt,du,dv,hl])
    (by linarith only [dr,ds,dt,du,dv,hl] : 5*(10*t)+5*5≤5*x) (by linarith only [dr,ds,dt,du,dv,hl]) hn
  have hh1 := h.span_cover (by decide : 0<3) (by decide : 0<5) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl] : 3<10*t) (by linarith only [dr,ds,dt,du,dv,hl] : 0<10*r)
    (by linarith only [dr,ds,dt,du,dv,hl] : 10*t≤3*(2*r)) (by linarith only [dr,ds,dt,du,dv,hl])
    (by linarith only [dr,ds,dt,du,dv,hl] : 5*(10*t)+3*5≤5*x) (by linarith only [dr,ds,dt,du,dv,hl]) hn
  have hh2 := h.span_cover (by decide : 0<5) (by decide : 0<5) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl] : 5<10*s) (by linarith only [dr,ds,dt,du,dv,hl] : 0<10*s)
    (by linarith only [dr,ds,dt,du,dv,hl] : 10*s≤5*(2*s)) (by linarith only [dr,ds,dt,du,dv,hl])
    (by linarith only [dr,ds,dt,du,dv,hl] : 5*(10*s)+5*5≤5*x) (by linarith only [dr,ds,dt,du,dv,hl]) hn
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul hh0 hh1) hh2
  have h₂ := Nat.mul_le_mul (le_refl (a (10*t)^2*a (10*s)^2*a (10*r)))
    (term_mono (show 10*u≤10*t by linarith only [dr,ds,dt,du,dv,hl]))
  exact le_trans h₂ (le_trans (le_of_eq (by ring)) (le_trans h₁ (le_of_eq (by ring))))

theorem Prior.joint_cap_mul (h : Prior n) (hn : 5*x≤n)
    (dr : 7*r=x) (ds : 11*s=x) (dt : 13*t=x) (du : 17*u=x) (dv : 19*v=x) (hl : 2000≤v)
    (hd : 3*d≤5*x+2) (hd' : 0<d) :
    (a (10*r)*a (10*s)*a (10*t)*a (10*u)*a (10*v)*a (2*x))^2*a d≤
      a (5*x-1)^7*(a (2*r)*a (2*s)*a (2*t))^2 := by
  have h₁ := Nat.mul_le_mul (h.joint_cap_left hn dr ds dt du dv hl hd hd')
    (h.joint_cap_right hn dr ds dt du dv hl)
  exact le_trans (le_of_eq (by ring)) (le_trans h₁ (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_cap_mul
