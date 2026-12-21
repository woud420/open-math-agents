import A211384Track22FiniteJointLossMildResetUpper

/-!
# Two pairings at the smallest deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_reset_line (h : Prior n) (hn : 35*x≤n) (hx : 100≤x)
    (hd : 17*u=x) (he : 19*v=x) (hq : 41≤q) :
    a (5*(7*v))*a (5*x)≤a (5*(7*x)-1)*a x ∧
    a (7*x)*a (7*x)≤a (5*(7*x)-1)*a (q*u) := by
  have h₁ := Nat.mul_le_mul_right u hq
  have h₂ := h.span_cover (by decide : 0<2) (by decide : 0<7) (by decide)
    (by linarith only [hx,he] : 2<5*(7*v)) (by linarith only [hx,hn] : 0<5*x)
    (by linarith only [hx,he] : 5*(7*v)≤2*x) (by linarith only [hx,hn])
    (by linarith only [hx,he] : 7*(5*(7*v))+2*7≤5*(7*x))
    (by linarith only [hx,hn]) (by linarith only [hx,hn])
  have h₃ := h.span_cover (by decide : 0<3) (by decide : 0<3) (by decide)
    (by linarith only [hx,hn] : 3<7*x) (by linarith only [hx,hn] : 0<7*x)
    (by linarith only [hx,hd,h₁] : 7*x≤3*(q*u)) (by linarith only [hx,hd,h₁])
    (by linarith only [hx,hn] : 3*(7*x)+3*3≤5*(7*x)) (by linarith only [hx,hn]) (by linarith only [hx,hn])
  exact ⟨h₂,h₃⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_reset_line
