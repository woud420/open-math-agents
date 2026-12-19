import A211384Track22SpreadRow

/-!
# The exceptional deletions in a close pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A F R S H s : Nat} {l : List Nat}

structure RowClose (i j : Nat) : Prop where
  ne : i≠j
  left : i≤6*j
  right : j≤6*i

theorem RowClose.flip (h : RowClose i j) : RowClose j i := ⟨h.ne.symm,h.right,h.left⟩

def RowEdge (p A i j : Nat) : Prop :=
  (p%3=1 ∧ ∃ r s d x, IsPrime r ∧ IsPrime s ∧ r≠s ∧ A=r*d ∧ A=s*x ∧
    r%3=2 ∧ s%3=2 ∧ (i=d ∨ i=p*d) ∧ (j=x ∨ j=p*x) ∧
    ∀ v, Factor A v → v≠r → v≠s → v%3=1) ∨
  (p%3=2 ∧ ∃ r d, IsPrime r ∧ r≠p ∧ A=r*d ∧ r%3=2 ∧ (i=p*d ∨ j=p*d) ∧
    ∀ v, Factor A v → v≠p → v≠r → v%3=1)

theorem RowEdge.flip (h : RowEdge p A i j) : RowEdge p A j i := by
  rcases h with ⟨ha,r,s,d,x,hr,hs,hn,he,hf,h₁,h₂,h₃,h₄,hv⟩|⟨ha,r,d,hr,hn,he,h₁,h₂,hv⟩
  · exact .inl ⟨ha,s,r,x,d,hs,hr,hn.symm,hf,he,h₂,h₁,h₄,h₃,fun v ht hu hw=>hv v ht hw hu⟩
  exact .inr ⟨ha,r,d,hr,hn,he,h₁,h₂.symm,hv⟩

theorem SpreadRow.near (f : SpreadRow n b p A w)
    (hi : Live p A i) (hj : Live p A j) (hc : RowClose i j)
    (ha : i=R*F) (hb : j=S*F)
    (he : p*A=H*(R*(S*F))) (hh : H=1 ∨ H=p)
    (hs : ∀ v, Factor A v → v≠p → v≠r → v≠s → v∣F) :
    NearPair (p*A) w p R S F H := by
  have hl := f.large
  have hx := (f.live hi).1
  have hy := (f.live hj).1
  rw [ha] at hx
  rw [hb] at hy
  have hf : 0<F := Nat.pos_of_mul_pos_left (by omega : 0<R*F)
  have hv (v) : ∃ t, Factor F t ∧ v≠t := by
    obtain ⟨t,ht,hp,hr,hs',hne⟩ := f.spare r s v
    exact ⟨t,⟨ht.prime,hs t ht hp hr hs'⟩,hne.symm⟩
  obtain ⟨t,ht,_⟩ := hv 0
  have hm : F∣p*A := ⟨H*(R*S),by rw [he];ac_rfl⟩
  refine ⟨he,hh,⟨Nat.pos_of_mul_pos_right (by omega : 0<R*F),
    Nat.pos_of_mul_pos_right (by omega : 0<S*F),hf⟩,⟨hx,hy⟩,?_,
    Nat.le_trans (f.least _ ⟨ht.prime,Nat.dvd_trans ht.dvd hm⟩) (Nat.le_of_dvd hf ht.dvd),
    fun v _=>hv v⟩
  exact ⟨fun eq=>hc.ne (by rw [ha,hb,eq]),
    Nat.le_of_mul_le_mul_right (by rw [Nat.mul_assoc,←ha,←hb];exact hc.right) hf,
    Nat.le_of_mul_le_mul_right (by rw [Nat.mul_assoc,←ha,←hb];exact hc.left) hf⟩

theorem row_inverse (h : (r*s)%3=1) : r%3=s%3 := by
  rw [Nat.mul_mod] at h
  have : r%3=0 ∨ r%3=1 ∨ r%3=2 := by omega
  rcases this with he|he|he <;> rw [he] at h <;> omega

theorem SpreadRow.color (f : SpreadRow n b p A w)
    (g : NearPair (p*A) w p R S F H) (hr : 1<R) (hs : 1<S) (hH : H%3=1) :
    R%3=2 ∧ S%3=2 ∧ F%3=1 ∧ ∀ v, Factor F v → v%3=1 := by
  obtain ⟨hm,hf,hv⟩ := g.shared f.toSpreadTrial (by have := f.hi;omega) hr hs
  have he := f.one
  rw [g.prod,←Nat.mul_assoc R,Nat.mul_mod,hH,Nat.one_mul,Nat.mod_mod,
    Nat.mul_mod (R*S),hf,Nat.mul_one,Nat.mod_mod] at he
  have := row_inverse he
  exact ⟨by omega,by omega,hf,hv⟩

end A211384Rounding
#print axioms A211384Rounding.RowEdge.flip
#print axioms A211384Rounding.SpreadRow.near
#print axioms A211384Rounding.row_inverse
#print axioms A211384Rounding.SpreadRow.color
