import A211384Track22FourBoundOneEdge

/-!
# The initial row data and the two standard spacing conditions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem SingleRow.data (f : SingleRow n b p A w s) (hs : l.Pairwise (fun i j=>j<i))
    (hl : ∀ i∈l, Removed p A i ∧ s∣i ∧ 10^10≤i) : ManyRowData b p A l := by
  have hh := f.large
  have hr : ∀ i∈l, Removed p A i := fun i hi=>(hl i hi).1
  have ht : ∀ i∈l, Removed p A i ∧ s∣i := fun i hi=>⟨hr i hi,(hl i hi).2.1⟩
  have h (i) (hi : i∈manyRows p A l) := f.member (single_member ht hi)
  refine ⟨f.prime.large,fun i hi=>⟨(hl i hi).2.2,Nat.le_of_lt (f.less (hr _ hi))⟩,
    hs.imp (fun he=>Nat.le_of_lt he),f.distinct hs hr,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨h₁,_,h₂,_⟩ := h i hi
    exact (f.part h₁ (by omega)).2.2
  · intro i hi j hj he
    exact Nat.le_of_lt (f.space (h i hi).1 (h j hj).1 (h i hi).2.1 (h j hj).2.1 he).1
  · intro i hi he
    obtain ⟨h₁,_,h₂,h₃⟩ := h i hi
    exact f.third h₁ (by omega) h₃ he
  · intro i hi j hj he
    by_cases ho : i<j
    · have := (f.space (h i hi).1 (h j hj).1 (h i hi).2.1 (h j hj).2.1 ho).2 (h j hj).2.2.2 he
      omega
    omega
  intro hp
  exact (row_inverse f.one).symm.trans hp

theorem SingleColumn.bad (h : SingleColumn p A s r d)
    (f : SingleRow n b p A w s) (he : r%3=2) : SingleBad p A s r :=
  ⟨h.factor,h.2.1,h.ne f,he⟩

theorem SingleColumn.residue (h : SingleColumn p A s r d)
    (f : SingleRow n b p A w s) (he : ¬SingleBad p A s r) : r%3=1 :=
  (f.unit (Nat.dvd_mul_left_of_dvd h.factor.dvd p)).resolve_right (fun hi=>he (h.bad f hi))

theorem SingleColumn.same (h : SingleColumn p A s r d)
    (h' : SingleColumn p A s r x) : d=x :=
  Nat.eq_of_mul_eq_mul_left (by have := h.1.large;omega : 0<r) (h.2.2.1.symm.trans h'.2.2.1)

theorem SingleRow.other (f : SingleRow n b p A w s) (hi : SingleMember p A s i)
    (hp : p%3=1) (hr : SingleColumn p A s r x) (hq : SingleColumn p A s q y)
    (hv : ∀ v, SingleBad p A s v → v=r ∨ v=q)
    (h₁ : i≠x) (h₂ : i≠p*x) (h₃ : i≠y) (h₄ : i≠p*y) : i%3=1 := by
  have ha := (row_inverse f.one).symm.trans hp
  rcases hi with rfl|⟨v,z,hz,hi⟩
  · exact ha
  have hh : ¬SingleBad p A s v := by
    intro he
    rcases hv v he with hv'|hv'
    · subst v
      have := hz.same hr
      subst z
      omega
    subst v
    have := hz.same hq
    subst z
    omega
  have ht := hz.residue f hh
  rw [hz.2.2.1,Nat.mul_mod,ht,Nat.one_mul,Nat.mod_mod] at ha
  rcases hi with rfl|rfl
  · exact ha
  rw [Nat.mul_mod,hp,ha]

end A211384Rounding
#print axioms A211384Rounding.SingleRow.data
#print axioms A211384Rounding.SingleColumn.bad
#print axioms A211384Rounding.SingleColumn.residue
#print axioms A211384Rounding.SingleColumn.same
#print axioms A211384Rounding.SingleRow.other
