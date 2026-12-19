import A211384Track22FourBoundOneExceptional

/-!
# Reciprocal spacing for any two products of the bounded good factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem SingleFactor.product (f : SingleSpecial n b p A w s) (hq : SingleFactor p A s q)
    (hr : SingleFactor p A s r) (hne : q≠r) :
    0<q*r ∧ q*r∣A ∧ ¬s∣q*r ∧ q*r%3=1 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hq.props f
  obtain ⟨h₅,h₆,h₇,h₈⟩ := hr.props f
  refine ⟨Nat.mul_pos h₁ h₅,?_,fun he=>h₈ ((f.key.coprime_of_not_dvd h₄).dvd_of_dvd_mul_left he),
    by rw [Nat.mul_mod,h₃,h₇]⟩
  rcases hq with rfl|⟨d,hd⟩
  · rwa [Nat.one_mul]
  rcases hr with rfl|⟨x,hx⟩
  · rwa [Nat.mul_one]
  exact (hd.factor.coprime hx.factor hne).mul_dvd_of_dvd_of_dvd h₂ h₆

theorem SingleSpecial.reciprocal (f : SingleSpecial n b p A w s)
    (hd : d∣A) (hh : ¬s∣d) (he : d%3=1) :
    ∃ i, 0<i ∧ p*A=d*i ∧ s∣i ∧ i%3=1 := by
  obtain ⟨x,hx⟩ := hd
  have ht : p*A=d*(p*x) := by rw [hx,Nat.mul_left_comm]
  have hu : s∣x := (f.key.coprime_of_not_dvd hh).dvd_of_dvd_mul_left (by rw [←hx];exact f.partA)
  have hm := f.one
  rw [ht] at hm
  exact ⟨p*x,Nat.pos_of_mul_pos_left (by rw [←ht];have := f.low.1;omega : 0<d*(p*x)),
    ht,Nat.dvd_mul_left_of_dvd hu p,(row_inverse hm).symm.trans he⟩

theorem SingleSpecial.ratio (f : SingleSpecial n b p A w s)
    (hd : 0<x ∧ x∣A ∧ ¬s∣x ∧ x%3=1) (he : 0<y ∧ y∣A ∧ ¬s∣y ∧ y%3=1)
    (hx : 1<x) (ho : x<y) : 6*x<y := by
  obtain ⟨i,hi,hi',hi'',ht⟩ := f.reciprocal hd.2.1 hd.2.2.1 hd.2.2.2
  obtain ⟨j,hj,hj',hj'',_⟩ := f.reciprocal he.2.1 he.2.2.1 he.2.2.2
  have hl := Nat.lt_of_mul_lt_mul_left (show x*j<x*i by
    rw [←hi',hj'];exact Nat.mul_lt_mul_of_pos_right ho hj)
  have hs := (f.space (show j∣p*A from ⟨y,by rw [hj',Nat.mul_comm]⟩)
    ⟨x,by rw [hi',Nat.mul_comm x]⟩ hj'' hi'' hl).2 (by rw [hi'];exact lt_index hx hi) ht
  have h' := Nat.mul_lt_mul_of_pos_left hs hd.1
  rw [Nat.mul_left_comm x,←Nat.mul_assoc,←hi',hj'] at h'
  exact Nat.lt_of_mul_lt_mul_right h'

theorem SingleSpecial.ratio_eq (f : SingleSpecial n b p A w s)
    (hd : 0<x ∧ x∣A ∧ ¬s∣x ∧ x%3=1) (he : 0<y ∧ y∣A ∧ ¬s∣y ∧ y%3=1)
    (hx : 1<x) (hy : 1<y) (h₁ : y≤6*x) (h₂ : x≤6*y) : x=y := by
  by_cases hh : x<y
  · have := f.ratio hd he hx hh
    omega
  by_cases hh' : y<x
  · have := f.ratio he hd hy hh'
    omega
  omega

end A211384Rounding
#print axioms A211384Rounding.SingleFactor.product
#print axioms A211384Rounding.SingleSpecial.reciprocal
#print axioms A211384Rounding.SingleSpecial.ratio
#print axioms A211384Rounding.SingleSpecial.ratio_eq
