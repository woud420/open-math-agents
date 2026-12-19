import A211384Track22FourBoundOneData

/-!
# The standard budget applies when a bounded prime has residue two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem SingleHit.hit_one (h : SingleHit p A s i j)
    (hp : p%3=1) (hu : SingleBad p A s u) (he : A=u*d) :
    (i=d ∨ i=p*d) ∨ (j=d ∨ j=p*d) := by
  rcases h with ⟨_,r,q,x,y,hr,hq,hi,hj,_,hv⟩|⟨ha,_⟩
  · have h₁ : 0<u := by have := hu.1.prime.large;omega
    rcases hv u hu with rfl|rfl
    · have := Nat.eq_of_mul_eq_mul_left h₁ (hr.2.2.1.symm.trans he)
      subst x
      exact .inl hi
    have := Nat.eq_of_mul_eq_mul_left h₁ (hq.2.2.1.symm.trans he)
    subst y
    exact .inr hj
  omega

theorem SingleHit.hit_two (h : SingleHit p A s i j) (f : SingleRow n b p A w s)
    (hp : p%3=2) (hu : SingleBad p A s u) (he : A=u*d)
    (hm : ∀ q, SingleBad p A s q → q≤u) : i=p*d ∨ j=p*d := by
  rcases h with ⟨ha,_⟩|⟨_,r,x,hr,hi,hv,hf⟩
  · omega
  have := hv u hu
  have := hm r (hr.bad f (hf ⟨u,hu⟩))
  have hh : r=u := by omega
  subst r
  have := Nat.eq_of_mul_eq_mul_left (by have := hu.1.prime.large;omega : 0<u)
    (hr.2.2.1.symm.trans he)
  subst x
  exact hi

theorem SingleRow.normal (f : SingleRow n b p A w s) (h : ManyRowData b p A l)
    (hl : ∀ i∈l, Removed p A i ∧ s∣i)
    (ht : p%3=1 ∨ ∃ u, SingleBad p A s u) : ManyData b p A l := by
  refine ⟨h,?_⟩
  have hh (i) (hi : i∈manyRows p A l) := single_member hl hi
  have hedge (i) (hi : i∈manyRows p A l) (j) (hj : j∈manyRows p A l)
      (he : i<j) (hf : ¬9*i≤2*j) := f.edge (hh i hi) (hh j hj) ⟨by omega,by omega,by omega⟩
  by_cases hm : ∃ i j, SingleHit p A s i j
  · right
    obtain ⟨i,j,hg⟩ := hm
    rcases hg with ⟨hp,r,q,d,x,hr,hq,_,_,hc,hv⟩|⟨hp,_⟩
    · have hb : ∃ u, SingleBad p A s u := by
        rcases hc with hc|hc
        · exact ⟨r,hr.bad f hc⟩
        exact ⟨q,hq.bad f hc⟩
      obtain ⟨u,hu⟩ := hb
      obtain ⟨z,hz⟩ := hu.1.dvd
      refine .inl ⟨hp,z,if u=r then x else d,?_,?_⟩
      · intro i hi j hj ha hb hc
        apply Nat.le_of_not_gt
        intro he
        have := (hedge i hi j hj hc (Nat.not_le_of_gt he)).hit_one hp hu hz
        omega
      intro i hi h₁ h₂ h₃ h₄
      rcases hv u hu with e|e
      · subst u
        have := Nat.eq_of_mul_eq_mul_left (by have := hr.1.large;omega : 0<r)
          (hr.2.2.1.symm.trans hz)
        subst z
        simp only at h₃ h₄
        exact f.other (hh i hi) hp hr hq hv h₁ h₂ h₃ h₄
      subst u
      have := Nat.eq_of_mul_eq_mul_left (by have := hq.1.large;omega : 0<q)
        (hq.2.2.1.symm.trans hz)
      subst z
      by_cases h₅ : q=r
      · subst q
        have := hq.same hr
        subst x
        exact f.other (hh i hi) hp hr hq hv h₁ h₂ h₁ h₂
      simp only [if_neg h₅] at h₃ h₄
      exact f.other (hh i hi) hp hr hq hv h₃ h₄ h₁ h₂
    obtain ⟨u,hu,hv⟩ := largest_bounded (ht.resolve_left (by omega))
      (fun _ h=>Nat.le_of_dvd f.pos h.1.dvd)
    obtain ⟨d,hd⟩ := hu.1.dvd
    refine .inr ⟨hp,d,?_,?_⟩
    · intro i hi j hj ha hb hc
      apply Nat.le_of_not_gt
      intro he
      have := (hedge i hi j hj hc (Nat.not_le_of_gt he)).hit_two f hp hu hd hv
      omega
    intro i hi
    rcases f.unit (Nat.dvd_trans (hl i hi).1.dvd (Nat.dvd_mul_left A p)) with hx|hx
    · exact .inl hx
    exact .inr (by rw [Nat.mul_mod,hp,hx])
  left
  intro i hi j hj _ _ hc
  exact Nat.le_of_not_gt (fun he=>hm ⟨i,j,hedge i hi j hj hc (Nat.not_le_of_gt he)⟩)

end A211384Rounding
#print axioms A211384Rounding.SingleHit.hit_one
#print axioms A211384Rounding.SingleHit.hit_two
#print axioms A211384Rounding.SingleRow.normal
