import A211384Track22FiniteJointLossMildDuoMid

/-!
# Covering the last bounded pair of distinct large prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxHeartbeats 900000 in
theorem Prior.joint_duo_top (h : Prior n) (hn : 5*x≤n)
    (dr : 7*r=x) (ds : 11*s=x) (dt : 13*t=x) (du : 17*u=x) (dv : 19*v=x) (hl : 2000≤v)
    (ha : 41*x≤2*i*61+3) (hb : 2*i*37≤43*x) (hc : 41*x≤2*j*123+3) (hd : 2*j*64≤43*x) :
    (a (10*r)*a (10*s)*a (10*t)*a (10*u)*a (10*v)*a (2*x))^2*a (2*i)*a (2*j)≤
      a (5*x-1)^7*(a (2*r)*a (2*s)*a (2*t))^2*a i*a j := by
  have hh0 := h.span_cover (by decide : 0<7) (by decide : 0<2) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 7<2*x) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 0<10*u)
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 2*x≤7*(i)) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd])
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 2*(2*x)+7*2≤5*x) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd]) hn
  have hh1 := h.span_cover (by decide : 0<6) (by decide : 0<3) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 6<10*r) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 0<10*t)
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 10*r≤6*(2*r)) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd])
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 3*(10*r)+6*3≤5*x) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd]) hn
  have hh2 := h.span_cover (by decide : 0<6) (by decide : 0<5) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 6<10*s) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 0<10*t)
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 10*s≤6*(j)) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd])
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 5*(10*s)+6*5≤5*x) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd]) hn
  have hh3 := h.span_cover (by decide : 0<2) (by decide : 0<9) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 2<10*v) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 0<2*x)
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 10*v≤2*(2*r)) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd])
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 9*(10*v)+2*9≤5*x) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd]) hn
  have hh4 := h.span_cover (by decide : 0<8) (by decide : 0<3) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 8<10*r) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 0<10*v)
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 10*r≤8*(2*s)) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd])
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 3*(10*r)+8*3≤5*x) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd]) hn
  have hh5 := h.span_cover (by decide : 0<6) (by decide : 0<5) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 6<10*s) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 0<10*u)
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 10*s≤6*(2*t)) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd])
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 5*(10*s)+6*5≤5*x) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd]) hn
  have hh6 := h.span_cover (by decide : 0<7) (by decide : 0<4) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 7<2*i) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 0<2*j)
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 2*i≤7*(2*s)) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd])
    (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 4*(2*i)+7*4≤5*x) (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd]) hn
  have h₀ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hh0 hh1) (Nat.mul_le_mul hh2 hh3))
    (Nat.mul_le_mul (Nat.mul_le_mul hh4 hh5) hh6)
  have h₁ := positive (by linarith only [dr,ds,dt,du,dv,hl,ha,hb,hc,hd] : 0<2*t)
  exact le_trans (le_of_eq (by ring)) (le_trans h₀ (le_trans (Nat.le_mul_of_pos_right _ h₁) (le_of_eq (by ring))))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_duo_top
