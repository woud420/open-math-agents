import A211384Track22FiniteJointLossMildCapSix

/-!
# Adding a third copy of the deletion product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_bump_left (h : Prior n) (hn : 5*x≤n)
    (dr : 7*r=x) (ds : 11*s=x) (dt : 13*t=x) (du : 17*u=x) (dv : 19*v=x) (hl : 2000≤v) :
    a (10*v)*a (10*u)^2*a (2*x)≤a (5*x-1)^2*(a (2*s)*a (2*t)) := by
  have hh0 := h.span_cover (by decide : 0<2) (by decide : 0<15) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 2<5*u) (by linarith only [dr,ds,dt,du,dv,hl,hn] : 0<15*r)
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 5*u≤2*(2*t)) (by linarith only [dr,ds,dt,du,dv,hl,hn])
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 15*(5*u)+2*15≤5*x) (by linarith only [dr,ds,dt,du,dv,hl,hn]) (by linarith only [dr,ds,dt,du,dv,hl,hn])
  have hh1 := h.span_cover (by decide : 0<3) (by decide : 0<4) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 3<10*v) (by linarith only [dr,ds,dt,du,dv,hl,hn] : 0<10*u)
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 10*v≤3*(2*s)) (by linarith only [dr,ds,dt,du,dv,hl,hn])
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 4*(10*v)+3*4≤15*r) (by linarith only [dr,ds,dt,du,dv,hl,hn]) (by linarith only [dr,ds,dt,du,dv,hl,hn])
  have hh2 := h.span_cover (by decide : 0<2) (by decide : 0<7) (by decide)
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 2<10*u) (by linarith only [dr,ds,dt,du,dv,hl,hn] : 0<2*x)
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 10*u≤2*(5*u)) (by linarith only [dr,ds,dt,du,dv,hl,hn])
    (by linarith only [dr,ds,dt,du,dv,hl,hn] : 7*(10*u)+2*7≤5*x) (by linarith only [dr,ds,dt,du,dv,hl,hn]) (by linarith only [dr,ds,dt,du,dv,hl,hn])
  have hr := le_trans hh1 (Nat.mul_le_mul_right _ (term_mono (Nat.sub_le _ _)))
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul hh0 hr) hh2
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive (by linarith only [dr,ds,dt,du,dv,hl,hn] : 0<5*u))
    (positive (by linarith only [dr,ds,dt,du,dv,hl,hn] : 0<15*r)))
  exact le_trans (le_of_eq (by ring)) (le_trans h₁ (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_bump_left
