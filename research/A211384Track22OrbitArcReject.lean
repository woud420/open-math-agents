import A211384Track22OrbitArcLattice

/-!
# A large odd scale forces an earlier small doubling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_arc_reject (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hu : Q d (p*x)=Q d ((p+1)*x)) (ho : ¬2∣d) (hl : 16≤d) :
    ∃ i, p≤i ∧ p*(p-1)≤4*x*i ∧ 2*i<d*p ∧ Q 2 i<Q 4 x := by
  have hi := lt_index hd (by omega : 0<x)
  have hv := Nat.le_mul_of_pos_right d (by omega : 0<x)
  have hx' := Nat.mul_le_mul_right x hl
  have hn := Nat.mul_le_mul_left p (Nat.sub_le p 1)
  have hn' := Nat.le_mul_of_pos_left (p*p) (by omega : 0<x)
  obtain ⟨i,ha,_,hb,hc,hg⟩ := h.orbit_inset_product (by omega : 0<x)
    (by omega : 16*x≤p) (by omega : 16*x≤p-1) (by omega)
  have hs' : 2*i<d*p := by
    apply Nat.lt_of_mul_lt_mul_left (a:=x)
    rw [←he,Nat.mul_left_comm p,Nat.mul_comm p x,Nat.mul_left_comm d x] at hc
    exact hc
  have hf := (h.orbit_arc_stair hp hd hx he hs hw hu ho).2.2.2
  have ht := gap (Nat.le_of_lt hs')
  rw [←hf,←quot 4 x,←Nat.mul_assoc,←Nat.mul_assoc] at hg
  have hh := Nat.le_of_mul_le_mul_right hg (positive (by omega : 0<x))
  refine ⟨i,ha,hb,hs',?_⟩
  apply Nat.lt_of_not_ge
  intro hm
  have := Nat.mul_le_mul_right (a (d*p)) hm
  have := Nat.mul_lt_mul_of_pos_left (by omega : a (2*i)<a (d*p))
    (q_pos (by decide : 0<4) (by omega : 0<x))
  rw [Nat.mul_comm (a (2*i))] at hh
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_arc_reject
