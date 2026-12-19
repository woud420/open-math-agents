import A211384Track22SpreadClass

/-!
# One deletion accounts for all close pairs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A F R S H s : Nat} {l : List Nat}

theorem RowEdge.hit_one (h : RowEdge p A i j)
    (hp : p%3=1) (hr : IsPrime r) (he : A=r*d) (ht : r%3=2) :
    (i=d ∨ i=p*d) ∨ (j=d ∨ j=p*d) := by
  rcases h with ⟨_,q,s,x,y,hq,hs,_,hx,hy,_,_,hi,hj,hv⟩|⟨ha,_⟩
  · have h₁ : 0<r := by have := hr.large;omega
    by_cases h₂ : r=q
    · subst q
      have := Nat.eq_of_mul_eq_mul_left h₁ (hx.symm.trans he)
      subst x
      exact .inl hi
    by_cases h₃ : r=s
    · subst s
      have := Nat.eq_of_mul_eq_mul_left h₁ (hy.symm.trans he)
      subst y
      exact .inr hj
    have := hv r ⟨hr,d,he⟩ h₂ h₃
    omega
  omega

theorem RowEdge.hit_two (h : RowEdge p A i j)
    (hp : p%3=2) (hr : IsPrime r) (he : A=r*d) (ht : r%3=2) (hn : r≠p) :
    i=p*d ∨ j=p*d := by
  rcases h with ⟨ha,_⟩|⟨_,q,x,_,_,hx,_,hi,hv⟩
  · omega
  by_cases h₂ : r=q
  · subst q
    have := Nat.eq_of_mul_eq_mul_left (by have := hr.large;omega : 0<r) (hx.symm.trans he)
    subst x
    exact hi
  have := hv r ⟨hr,d,he⟩ hn h₂
  omega

theorem SpreadRow.other (f : SpreadRow n b p A w) (hi : Live p A i)
    (hp : p%3=1) (hr : IsPrime r) (hs : IsPrime s) (he : A=r*x) (hf : A=s*y)
    (hv : ∀ v, Factor A v → v≠r → v≠s → v%3=1)
    (h₁ : i≠x) (h₂ : i≠p*x) (h₃ : i≠y) (h₄ : i≠p*y) : i%3=1 := by
  have ha := (row_inverse f.one).symm.trans hp
  have hm (d) (hd : Removed p A d) (hl : i=d ∨ i=p*d) : i%3=1 := by
    obtain ⟨q,hq,_,hg⟩ := hd
    have hn : q≠r := by
      intro hh
      subst q
      have := Nat.eq_of_mul_eq_mul_left (by have := hr.large;omega : 0<r) (hg.symm.trans he)
      subst d
      omega
    have hn' : q≠s := by
      intro hh
      subst q
      have := Nat.eq_of_mul_eq_mul_left (by have := hs.large;omega : 0<s) (hg.symm.trans hf)
      subst d
      omega
    have ht := hv q ⟨hq,d,hg⟩ hn hn'
    rw [hg,Nat.mul_mod,ht,Nat.one_mul,Nat.mod_mod] at ha
    rcases hl with h|h
    · rwa [h]
    rw [h,Nat.mul_mod,hp,ha]
  rcases hi with h|h|⟨d,hd,hl⟩
  · rwa [h]
  · exact hm _ h (.inl rfl)
  exact hm _ hd (.inr hl)

end A211384Rounding
#print axioms A211384Rounding.RowEdge.hit_one
#print axioms A211384Rounding.RowEdge.hit_two
#print axioms A211384Rounding.SpreadRow.other
