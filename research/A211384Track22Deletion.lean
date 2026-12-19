import A211384Track22TriplingGap

/-!
# Two divisors remaining after different prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def Removed (p x d : Nat) := ∃ r, IsPrime r ∧ r≠p ∧ x=r*d

theorem Removed.dvd (h : Removed p x d) : d∣x := by
  obtain ⟨r,_,_,he⟩ := h
  rw [he]
  exact Nat.dvd_mul_left ..

theorem Removed.lt (h : Removed p x d) (hx : 0<x) : d<x := by
  obtain ⟨r,hr,_,he⟩ := h
  subst x
  exact lt_index hr.large (Nat.pos_of_mul_pos_left hx)

theorem Removed.divides_other (h : Removed b x d) (hp : IsPrime p)
    (he : x=p*y) (hne : d≠y) (hx : 0<x) : p∣d := by
  obtain ⟨q,hq,_,hd⟩ := h
  have hn : ¬p∣q := by
    intro hh
    have := (hq.factors p hh).resolve_left (by have := hp.large;omega)
    subst p
    exact hne (Nat.mul_left_cancel (Nat.pos_of_mul_pos_right (hd ▸ hx : 0<q*d))
      (hd.symm.trans he))
  exact (hp.coprime_of_not_dvd hn).dvd_of_dvd_mul_left ⟨y,hd.symm.trans he⟩

theorem Removed.common (h : Removed p x d) (h' : Removed p x y) (hx : 0<x) (hl : d<y) :
    ∃ r s t, IsPrime r ∧ IsPrime s ∧ r≠p ∧ s≠p ∧ 0<t ∧
      d=r*t ∧ y=s*t ∧ x=d*s := by
  obtain ⟨r,hr,hm,he⟩ := h'
  obtain ⟨t,ht⟩ := h.divides_other hr he (by omega) hx
  obtain ⟨s,hs,hn,hd⟩ := h
  refine ⟨r,s,t,hr,hs,hm,hn,?_,ht,?_,by rwa [Nat.mul_comm]⟩
  · have := Nat.pos_of_dvd_of_pos (show d∣x by rw [hd];exact Nat.dvd_mul_left ..) hx
    exact Nat.pos_of_mul_pos_left (ht ▸ this : 0<r*t)
  rw [ht,Nat.mul_left_comm s r] at hd
  exact Nat.mul_left_cancel (by have := hr.large;omega : 0<r) (he.symm.trans hd)

theorem Removed.top (h : Removed 3 x d) (hx : ¬2∣x) :
    6*d≤x ∨ x=5*d := by
  obtain ⟨r,hr,hn,he⟩ := h
  have hh := hr.large
  have ho : ¬2∣r := fun hd => hx (Nat.dvd_trans hd ⟨d,he⟩)
  by_cases hc : r=5
  · exact .inr (by rwa [←hc])
  rw [he]
  exact .inl (Nat.mul_le_mul_right _ (by omega))

end A211384Rounding
#print axioms A211384Rounding.Removed.divides_other
#print axioms A211384Rounding.Removed.common
#print axioms A211384Rounding.Removed.top
