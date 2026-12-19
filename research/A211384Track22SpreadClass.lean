import A211384Track22SpreadMixed

/-!
# Classification of close pairs on the two rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A F R S H s : Nat} {l : List Nat}

theorem RowClose.unscale (h : RowClose (p*i) (p*j)) (hp : 0<p) : RowClose i j :=
  ⟨fun e=>h.ne (by rw [e]),
    Nat.le_of_mul_le_mul_left (by rw [Nat.mul_left_comm p];exact h.left) hp,
    Nat.le_of_mul_le_mul_left (by rw [Nat.mul_left_comm p];exact h.right) hp⟩

theorem row_far (hp : 17≤p) (hi : 0<i) (hc : RowClose (p*i) i) : False := by
  have := Nat.mul_le_mul_right i hp
  have := hc.left
  omega

theorem SpreadRow.two (f : SpreadRow n b p A w) (hx : Removed p A x) (hy : Removed p A y)
    (hi : i=x ∨ i=p*x) (hj : j=y ∨ j=p*y) (hc : RowClose i j) :
    RowEdge p A i j := by
  have hp := f.hi
  have ht := Nat.pos_of_dvd_of_pos hx.dvd f.pos
  obtain ⟨r,hr,ha,he⟩ := hx
  obtain ⟨s,hs,hb,hf⟩ := hy
  by_cases hn : r=s
  · subst s
    have hxy := Nat.eq_of_mul_eq_mul_left (by have := hr.large;omega : 0<r)
      (he.symm.trans hf)
    subst y
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact False.elim (hc.ne rfl)
    · exact False.elim (row_far hp ht hc.flip)
    · exact False.elim (row_far hp ht hc)
    exact False.elim (hc.ne rfl)
  obtain ⟨F,h₁⟩ := factor_of_other (show Factor A s from ⟨hs,_,hf⟩) he hr (Ne.symm hn)
  subst x
  have h₂ : y=r*F := Nat.eq_of_mul_eq_mul_left (by have := hs.large;omega : 0<s)
    (by rw [←hf,he,Nat.mul_left_comm r])
  subst y
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact (f.same_row hr hs hn ha hb he hc).1
  · exact (f.mixed hs hr (Ne.symm hn) hb ha hf hc.flip).flip
  · exact f.mixed hr hs hn ha hb he hc
  exact (f.same_row hr hs hn ha hb he (hc.unscale (by omega))).2

theorem SpreadRow.edge_top (f : SpreadRow n b p A w) (hj : Live p A j) (hc : RowClose A j) :
    RowEdge p A A j := by
  rcases hj with h|hd|⟨d,⟨r,hr,ha,he⟩,rfl⟩
  · exact False.elim (hc.ne h.symm)
  · have ht := Nat.pos_of_dvd_of_pos hd.dvd f.pos
    obtain ⟨r,hr,_,he⟩ := hd
    have hh := f.least r ⟨hr,Nat.dvd_trans ⟨j,he⟩ (Nat.dvd_mul_left ..)⟩
    rw [he] at hc
    exact False.elim (row_far hh ht hc)
  exact f.top hr ha he hc

theorem SpreadRow.edge (f : SpreadRow n b p A w) (hi : Live p A i) (hj : Live p A j)
    (hc : RowClose i j) : RowEdge p A i j := by
  by_cases ha : i=A
  · subst i
    exact f.edge_top hj hc
  by_cases hb : j=A
  · subst j
    exact (f.edge_top hi hc.flip).flip
  rcases hi.resolve_left ha with hx|⟨x,hx,hx'⟩ <;>
    rcases hj.resolve_left hb with hy|⟨y,hy,hy'⟩
  · exact f.two hx hy (.inl rfl) (.inl rfl) hc
  · exact f.two hx hy (.inl rfl) (.inr hy') hc
  · exact f.two hx hy (.inr hx') (.inl rfl) hc
  exact f.two hx hy (.inr hx') (.inr hy') hc

end A211384Rounding
#print axioms A211384Rounding.RowClose.unscale
#print axioms A211384Rounding.row_far
#print axioms A211384Rounding.SpreadRow.two
#print axioms A211384Rounding.SpreadRow.edge_top
#print axioms A211384Rounding.SpreadRow.edge
