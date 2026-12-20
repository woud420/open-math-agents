import A211384Track22FiniteTieSliceNewDense

/-!
# An earlier term sharing a large divisor with the final quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem TieNewActive.active (h : TieNewActive p q x b i) (hp : 0<p) :
    TieActive p q x b i :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun he=>h.2.2.2.2
    (Nat.dvd_trans (tie_new_dvd hp h.1).1 he)⟩

theorem TieNewActive.loss (h : TieNewActive 2 q x (Nat.factorial b) i)
    (hb : 3≤b) (hq : 1<q) (hx : 0<x) :
    1< i ∧ 2*i<x ∧ b*a (2*i)≤(b+1)*a (2*i-1) ∧
    b<tieNew 2 q x i ∧ tieNew 2 q x i∣multiplier (2*i) ∧
    tieNew 2 q x i∣tieShare 2 q x ∧
    tieNew 2 q x i∣residual (Q q x) (Q q (2*i)) := by
  have hm := (h.active (by decide)).large hb
  have hv := tie_new_dvd (q:=q) (x:=x) (by decide : 0<2) h.1
  obtain ⟨d,⟨r,hr,ho,he⟩,hi⟩ := h.delete
  have hd := Nat.pos_of_mul_pos_left (by omega : 0<r*d)
  have ht := Nat.le_of_dvd hd hi
  have hh := Nat.mul_le_mul_right d (by have := hr.large;omega : 3≤r)
  have hp := Nat.pos_of_dvd_of_pos hv.1 (mul_pos_of_step (by omega))
  exact ⟨hm.1,by omega,hm.2.2,Nat.lt_of_not_ge fun he=>h.2.2.2.2
    (Nat.dvd_factorial hp he),hv.1,tie_new_share (by decide) hq hx h.2.2.1,
    tie_new_loss (by decide) (by omega) hx h.1 h.2.1 h.2.2.1⟩

theorem TieNewActive.hit (h : TieNewActive p q x b i) (hx : 0<x) (hd : Removed p x d)
    (hi : i∣d) (hp : 1<p) (hq : 1<q) :
    tieNew p q x i∣tieCost p q x d := by
  have hv := Nat.pos_of_dvd_of_pos hd.dvd hx
  have hh := positive (Nat.mul_pos (by omega : 0<p) hv)
  rw [tie_cost_term hp hq hx hd]
  apply Nat.dvd_trans (tie_new_dvd (by omega : 0<p) h.1).2
  apply (residual_spec (positive (Nat.mul_pos (by omega : 0<p) h.1))).mpr
  exact Nat.dvd_trans (divides (Nat.mul_dvd_mul_left p hi))
    ((residual_spec hh).mp (Nat.dvd_refl _))

end A211384Rounding
#print axioms A211384Rounding.TieNewActive.active
#print axioms A211384Rounding.TieNewActive.loss
#print axioms A211384Rounding.TieNewActive.hit
