import A211384Track22FiniteReturnOctaveSum

/-!
# A three-row certificate for the cubic threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_octave_sheet (hm : 21≤m) (hj : 6*m≤j+26)
    (hh : j≤8*m+8) :
    ∃ b u k, 0<b ∧ 2*u≤j ∧ (b+1)*(j-2*u)≤k*b ∧
      m*(2*j+2+u)+u*(u+1)*b<m*m*u ∧
      10+5*k+8*(2*m+1+2*u)≤10*j := by
  have ha : (m-21)*(m-21)+42*m=m*m+441 := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left]
    ring
  have hma : 42*m≤m*m+441 := by omega
  by_cases hx : j≤8*m-55
  · refine ⟨7,16,(8*(j-32)+6)/7,by decide,by omega,by omega,?_,?_⟩
    have hx' : j+55≤8*m := by omega
    · nlinarith only [hma,hm,Nat.mul_le_mul_left m hx']
    by_cases h₁ : j=100
    · subst j
      omega
    omega
  by_cases hy : j≤10*m-62
  · refine ⟨5,20,(6*(j-40)+4)/5,by decide,by omega,by omega,?_,by omega⟩
    have hy' : j+62≤10*m := by omega
    nlinarith only [hma,hm,Nat.mul_le_mul_left m hy']
  refine ⟨4,24,(5*(j-48)+3)/4,by decide,by omega,by omega,?_,by omega⟩
  nlinarith only [hma,hm,Nat.mul_le_mul_left m hh]

end A211384Rounding
#print axioms A211384Rounding.return_octave_sheet
