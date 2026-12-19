import A211384Track22SpanPowerTie

/-!
# A minimal divisor with a large jump and two predecessor decreases
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def MinimalJump (z : Nat) :=
  3≤z ∧ 2*a (z-1)<a z ∧ ∀ d, 3≤d → d<z → d∣z → a d≤2*a (d-1)

theorem minimal_jump (hz : 3≤z) (hh : 2*a (z-1)<a z) :
    ∃ w, w∣z ∧ MinimalJump w := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    by_cases he : ∃ d, 3≤d ∧ d<z ∧ d∣z ∧ 2*a (d-1)<a d
    · obtain ⟨d,hd,hl,hv,hu⟩ := he
      obtain ⟨w,hw,hh⟩ := ih d hl hd hu
      exact ⟨w,Nat.dvd_trans hw hv,hh⟩
    exact ⟨z,Nat.dvd_refl _,hz,hh,fun d hd hl hv=>Nat.le_of_not_lt
      fun hu=>he ⟨d,hd,hl,hv,hu⟩⟩

theorem minimal_loss (hm : MinimalJump (t*y)) (ht : 1<t) (hy : 3≤y) :
    Q t (y-1)<Q t y := by
  have hv := hm.2.2 y hy (lt_index ht (by omega)) (Nat.dvd_mul_left ..)
  have hn := hm.2.1
  have hi := term_mono (by rw [Nat.mul_sub_one];omega : t*(y-1)≤t*y-1)
  rw [←quot t (y-1)] at hi
  rw [←quot t y] at hn
  apply Nat.lt_of_mul_lt_mul_right (a:=a y)
  apply Nat.lt_of_le_of_lt _ hn
  have hh := Nat.mul_le_mul_left (Q t (y-1)) hv
  rw [Nat.mul_left_comm] at hh
  exact Nat.le_trans hh (Nat.mul_le_mul_left _ hi)

theorem not_three_below (he : ¬ThreeDistinct z) (hd : w∣z) : ¬ThreeDistinct w := by
  rintro ⟨p,q,r,hp,hq,hr,hi,hj,hk,h₁,h₂,h₃⟩
  exact he ⟨p,q,r,hp,hq,hr,hi,hj,hk,Nat.dvd_trans h₁ hd,Nat.dvd_trans h₂ hd,Nat.dvd_trans h₃ hd⟩

theorem Prior.minimal_pair (h : Prior n) (hm : MinimalJump w) (hw : w<n)
    (hc : ¬ThreeDistinct w) :
    ∃ r t x, IsPrime r ∧ IsPrime t ∧ r<t ∧ 1<x ∧ w=r*(t*x) ∧
      Q r (t*x-1)<Q r x ∧ Q r (t*x)=Q r x ∧ Q t (r*x-1)<Q t x ∧ Q t (r*x)=Q t x := by
  obtain ⟨r,t,x,hr,ht,hl,hx,hz,_,_,he,hf⟩ := h.step_tie hm.1 hw hm.2.1 hc
  subst w
  have hv := lt_index ht.large (by omega : 0<x)
  have hu := lt_index hr.large (by omega : 0<x)
  have ha := minimal_loss hm hr.large (by omega)
  rw [Nat.mul_left_comm r t] at hm
  have hb := minimal_loss hm ht.large (by omega)
  exact ⟨r,t,x,hr,ht,hl,hx,rfl,by omega,he,by omega,hf⟩

end A211384Rounding
#print axioms A211384Rounding.minimal_jump
#print axioms A211384Rounding.minimal_loss
#print axioms A211384Rounding.not_three_below
#print axioms A211384Rounding.Prior.minimal_pair
