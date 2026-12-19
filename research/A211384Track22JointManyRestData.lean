import A211384Track22JointManyRest

/-!
# The deletion rows supply all remaining layout hypotheses
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem SpreadRow.data {A : Nat} {l : List Nat} (f : SpreadRow n b p A w)
    (hs : l.Pairwise (fun i j=>j<i)) (hl : ∀ d∈l, Removed p A d ∧ 10^10≤d)
    (hloss : ManyWide (manyRows p A l) (fun _=>True) ∨
      (p%3=1 ∧ ∃ e f, ManyWide (manyRows p A l) (fun i=>i≠e ∧ i≠p*e) ∧
        ∀ i∈manyRows p A l, i≠e → i≠p*e → i≠f → i≠p*f → i%3=1) ∨
      (p%3=2 ∧ ∃ e, ManyWide (manyRows p A l) (fun i=>i≠p*e) ∧
        ∀ i∈l, i%3=1 ∨ (p*i)%3=1)) : ManyData b p A l := by
  have hr : ∀ i∈l, Removed p A i := fun i hi=>(hl i hi).1
  have h : ∀ i∈manyRows p A l, Live p A i := fun _ hi=>live_rows hr hi
  have ht := f.large
  refine ⟨⟨f.prime.large,fun i hi=>⟨(hl i hi).2,Nat.le_of_lt (f.less (hr _ hi))⟩,
    hs.imp (fun he=>Nat.le_of_lt he),f.distinct hs hr,?_,
    fun i hi j hj he=>(f.space (h _ hi) (h _ hj) he).1,?_,?_,?_⟩,hloss⟩
  · intro i hi
    obtain ⟨h₁,_,h₂⟩ := f.live (h i hi)
    exact (f.part h₂ (by omega)).2.2
  · intro i hi he
    obtain ⟨h₁,h₂,h₃⟩ := f.live (h i hi)
    exact f.third h₃ (by omega) (Nat.lt_of_le_of_lt h₂ (lt_index f.prime.large f.pos)) he
  · intro i hi j hj he
    by_cases ho : i<j
    · have := (f.space (h i hi) (h j hj) ho).2 he
      omega
    omega
  intro hp
  have := f.one
  rwa [Nat.mul_mod,hp,Nat.one_mul,Nat.mod_mod] at this

end A211384Rounding
#print axioms A211384Rounding.SpreadRow.data
