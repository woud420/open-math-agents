import A211384Track22OrbitArcReject

/-!
# Removing parity from the obstruction to equal endpoint quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_arc_all (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hu : Q d (p*x)=Q d ((p+1)*x)) (hl : 16≤d) :
    ∃ i, p*x≤i ∧ p*(p-1)≤4*i ∧ 2*i<p*(p-1) ∧ Q 2 i<Q 4 x := by
  have hi := lt_index hd (by omega : 0<x)
  have hv := Nat.le_mul_of_pos_right d (by omega : 0<x)
  have hx' := Nat.mul_le_mul_right x hl
  have hn := Nat.mul_lt_mul_of_pos_left (by omega : p-1<p) (by omega : 0<p)
  have hz : p*x*(p-1)=x*(p*(p-1)) := by ac_rfl
  obtain ⟨i,ha,_,hb,hc,hg⟩ := h.orbit_inset_product (by omega : 0<x)
    (Nat.mul_le_mul_right x (show 16≤p by omega))
    (by omega : 16*x≤p-1) (by rw [hz];exact Nat.mul_le_mul_left x (Nat.le_of_lt hn))
  rw [hz] at hb hc
  rw [Nat.mul_comm 4 x,Nat.mul_assoc] at hb
  have hs' := Nat.lt_of_mul_lt_mul_left hc
  have hf : a (p*(p-1))*a x = a (p*x)*a (p-1) := by
    rw [←quot p (p-1),(h.orbit_arc_row hp hd hx he hs hw hu).2.2,←quot p x,
      Nat.mul_right_comm]
  have ht := gap (Nat.le_of_lt hs')
  rw [←hf,←quot 4 x,←Nat.mul_assoc,←Nat.mul_assoc] at hg
  have hh := Nat.le_of_mul_le_mul_right hg (positive (by omega : 0<x))
  refine ⟨i,ha,Nat.le_of_mul_le_mul_left hb (by omega),hs',?_⟩
  apply Nat.lt_of_not_ge
  intro hm
  have := Nat.mul_le_mul_right (a (p*(p-1))) hm
  have := Nat.mul_lt_mul_of_pos_left (by omega : a (2*i)<a (p*(p-1)))
    (q_pos (by decide : 0<4) (by omega : 0<x))
  rw [Nat.mul_comm (a (2*i))] at hh
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_arc_all
