import A211384Track22FourBoundOneMixed

/-!
# Classifying close pairs across the two rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem SingleRow.two (f : SingleRow n b p A w s)
    (hr : SingleColumn p A s r x) (hq : SingleColumn p A s q y)
    (hi : i=x ∨ i=p*x) (hj : j=y ∨ j=p*y) (hc : RowClose i j) :
    SingleHit p A s i j := by
  have hp := f.hi
  have he := hr.2.2.1
  have hf := hq.2.2.1
  have ht := Nat.pos_of_mul_pos_left (show 0<r*x by rw [←he];exact f.pos)
  by_cases hn : r=q
  · subst q
    have hxy := Nat.eq_of_mul_eq_mul_left (by have := hr.1.large;omega : 0<r)
      (he.symm.trans hf)
    subst y
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact False.elim (hc.ne rfl)
    · exact False.elim (row_far hp ht hc.flip)
    · exact False.elim (row_far hp ht hc)
    exact False.elim (hc.ne rfl)
  obtain ⟨F,h₁⟩ := factor_of_other hq.factor he hr.1 (Ne.symm hn)
  subst x
  have h₂ : y=r*F := Nat.eq_of_mul_eq_mul_left (by have := hq.1.large;omega : 0<q)
    (by rw [←hf,he,Nat.mul_left_comm r])
  subst y
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact f.pair_primes hr hq (.inl rfl) (.inl rfl) hc
  · exact (f.mixed hq hr hc.flip).flip
  · exact f.mixed hr hq hc
  exact f.pair_primes hr hq (.inr rfl) (.inr rfl) (hc.unscale (by omega))

theorem SingleRow.edge_top (f : SingleRow n b p A w s)
    (hj : SingleMember p A s j) (hc : RowClose A j) :
    SingleHit p A s A j := by
  rcases hj with h|⟨r,d,hr,rfl|rfl⟩
  · exact False.elim (hc.ne h.symm)
  · have ht := Nat.pos_of_mul_pos_left (by rw [←hr.2.2.1];exact f.pos : 0<r*j)
    have hh := f.first r ⟨hr.1,Nat.dvd_mul_left_of_dvd hr.factor.dvd p⟩
    rw [hr.2.2.1] at hc
    exact False.elim (row_far (by have := f.hi;omega) ht hc)
  exact f.top hr hc

theorem SingleRow.edge (f : SingleRow n b p A w s) (hi : SingleMember p A s i)
    (hj : SingleMember p A s j) (hc : RowClose i j) : SingleHit p A s i j := by
  rcases hi with rfl|⟨r,x,hr,hi⟩
  · exact f.edge_top hj hc
  rcases hj with rfl|⟨q,y,hq,hj⟩
  · exact (f.edge_top (.inr ⟨r,x,hr,hi⟩) hc.flip).flip
  exact f.two hr hq hi hj hc

end A211384Rounding
#print axioms A211384Rounding.SingleRow.two
#print axioms A211384Rounding.SingleRow.edge_top
#print axioms A211384Rounding.SingleRow.edge
