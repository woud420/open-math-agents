import A211384Track22FourBoundOneNormal

/-!
# When no bounded prime other than the least has residue two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

structure SingleSpecial (n b p A w s : Nat) extends SingleRow n b p A w s where
  residue : p%3=2
  good : ∀ u, ¬ SingleBad p A s u

def SingleFactor (p A s q : Nat) := q=1 ∨ ∃ d, SingleColumn p A s q d

structure SingleLink (p A s q r : Nat) : Prop where
  source : SingleFactor p A s q
  target : ∃ d, SingleColumn p A s r d
  lower : 2*(p*q)<r
  upper : r≤6*(p*q)

theorem SingleFactor.props (f : SingleSpecial n b p A w s)
    (h : SingleFactor p A s q) : 0<q ∧ q∣A ∧ q%3=1 ∧ ¬s∣q := by
  rcases h with rfl|⟨d,hd⟩
  · exact ⟨by decide,Nat.one_dvd _,rfl,fun hh=>by
      have := Nat.le_of_dvd (by decide : 0<1) hh
      have := f.key.large
      omega⟩
  exact ⟨by have := hd.1.large;omega,hd.factor.dvd,hd.residue f.toSingleRow (f.good q),
    fun hh=>hd.ne f.toSingleRow ((hd.1.factors s hh).resolve_left
      (by have := f.key.large;omega)).symm⟩

theorem SingleSpecial.upper (f : SingleSpecial n b p A w s) (h : SingleColumn p A s q d) :
    (p*d)%3=1 := by
  have he := f.one
  rw [h.2.2.1,Nat.mul_left_comm,Nat.mul_mod,h.residue f.toSingleRow (f.good q),
    Nat.one_mul,Nat.mod_mod] at he
  exact he

theorem SingleSpecial.lower (f : SingleSpecial n b p A w s) (h : SingleMember p A s i)
    (hi : i%3=2) : ∃ q, SingleFactor p A s q ∧ A=q*i := by
  rcases h with rfl|⟨q,d,hd,rfl|rfl⟩
  · exact ⟨1,.inl rfl,(Nat.one_mul _).symm⟩
  · exact ⟨q,.inr ⟨_,hd⟩,hd.2.2.1⟩
  have := f.upper hd
  omega

theorem SingleSpecial.link (f : SingleSpecial n b p A w s)
    (hi : SingleMember p A s i) (hj : SingleMember p A s j)
    (ho : i<j) (hu : j≤6*i) :
    ∃ q r d, SingleLink p A s q r ∧ SingleColumn p A s r d ∧ i=p*d := by
  obtain ⟨h₁,h₂,_,_⟩ := f.member hi
  obtain ⟨h₃,h₄,_,h₅⟩ := f.member hj
  obtain ⟨hv,hv'⟩ := f.space h₁ h₃ h₂ h₄ ho
  have hz : j%3=2 := (f.unit h₃).resolve_left (fun he=>by have := hv' h₅ he;omega)
  obtain ⟨q,hq,hq'⟩ := f.lower hj hz
  have ht : ∃ r d, SingleColumn p A s r d ∧ i=p*d := by
    rcases f.edge hi hj ⟨by omega,by omega,hu⟩ with ⟨ha,_⟩|⟨_,r,d,hr,hh,_⟩
    · have := f.residue
      omega
    refine ⟨r,d,hr,hh.resolve_right ?_⟩
    intro he
    rw [he,f.upper hr] at hz
    omega
  obtain ⟨r,d,hd,he⟩ := ht
  have ht' := Nat.pos_of_mul_pos_left (by rw [←hd.2.2.1];exact f.pos : 0<r*d)
  have hq₀ := (hq.props f).1
  refine ⟨q,r,d,⟨hq,⟨d,hd⟩,?_,?_⟩,hd,he⟩
  · apply Nat.lt_of_mul_lt_mul_right (b:=2*(p*q)) (a:=d)
    rw [show 2*(p*q)*d=q*(2*i) by rw [he];ac_rfl,←hd.2.2.1,hq']
    exact Nat.mul_lt_mul_of_pos_left hv hq₀
  apply Nat.le_of_mul_le_mul_right _ ht'
  rw [show 6*(p*q)*d=q*(6*i) by rw [he];ac_rfl,←hd.2.2.1,hq']
  exact Nat.mul_le_mul_left q hu

end A211384Rounding
#print axioms A211384Rounding.SingleFactor.props
#print axioms A211384Rounding.SingleSpecial.upper
#print axioms A211384Rounding.SingleSpecial.lower
#print axioms A211384Rounding.SingleSpecial.link
