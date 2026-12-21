import A211384Track22OrbitArcLoss

/-!
# A whole interval of small tripling quotients at an equal endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_arc_long (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hu : Q d (p*x)=Q d ((p+1)*x)) (hl : 48≤d) :
    ∃ i, p*x≤i ∧ p*(p-1)≤12*i ∧ 6*i<p*(p-1) ∧
      a (p*(p-1))≤Q 12 x*a i ∧
      ∀ v, i≤v → 3*v≤p*(p-1) → Q 3 v≤Q 12 x := by
  have hi := lt_index hd (by omega : 0<x)
  have hv := Nat.le_mul_of_pos_right d (by omega : 0<x)
  have hx' := Nat.mul_le_mul_right x hl
  have hn := Nat.mul_lt_mul_of_pos_left (by omega : p-1<p) (by omega : 0<p)
  have hz : p*x*(p-1)=x*(p*(p-1)) := by ac_rfl
  obtain ⟨i,ha,_,hb,hc,hg⟩ := h.orbit_inset_box (by omega : 1<12*x)
    (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right x (show 4*12≤p by omega) : 4*(12*x)≤p*x)
    (by rw [←Nat.mul_assoc];omega : 4*(12*x)≤p-1) (by
      rw [hz,Nat.mul_left_comm 2 x,Nat.mul_comm 12 x,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega))
  rw [hz,Nat.mul_comm 12 x,Nat.mul_assoc] at hb hc
  rw [Nat.mul_left_comm 2 x] at hc
  have hs' := Nat.lt_of_mul_lt_mul_left hc
  have hf : a (p*(p-1))*a x = a (p*x)*a (p-1) := by
    rw [←quot p (p-1),(h.orbit_arc_row hp hd hx he hs hw hu).2.2,←quot p x,
      Nat.mul_right_comm]
  rw [←hf,←quot 12 x,←Nat.mul_assoc,Nat.mul_comm (a i)] at hg
  have hh := Nat.le_of_mul_le_mul_right hg (positive (by omega : 0<x))
  refine ⟨i,ha,Nat.le_of_mul_le_mul_left hb (by omega),by omega,hh,?_⟩
  intro v hl' hr'
  have hz' := Nat.le_mul_of_pos_right p (by omega : 0<x)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<v))
  rw [quot]
  exact Nat.le_trans (term_mono hr') (Nat.le_trans hh (Nat.mul_le_mul_left _ (term_mono hl')))

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_arc_long
