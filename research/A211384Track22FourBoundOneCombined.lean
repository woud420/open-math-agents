import A211384Track22FourBoundOneLayout

/-!
# Selecting a budget for all bounded complementary factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem ManyRowData.single_raise (h : ManyRowData b p A l) (hb : b≤c) :
    ManyRowData c p A l :=
  ⟨h.large,h.bound,h.order,h.nodup,fun _ hi=>Nat.le_trans (h.low _ hi) hb,
    h.spaced,fun _ hi hh=>Nat.le_trans (h.extra _ hi hh) hb,h.separate,h.first⟩

theorem SingleRow.layout (f : SingleRow n b p A w s) (hs : l.Pairwise (fun i j=>j<i))
    (hl : ∀ i∈l, Removed p A i ∧ s∣i ∧ 10^10≤i) (hc : b≤c) :
    ∃ m, ManyLayout c p A l m := by
  have h := f.data hs hl
  have ht : ∀ i∈l, Removed p A i ∧ s∣i := fun i hi=>⟨(hl i hi).1,(hl i hi).2.1⟩
  by_cases hm : p%3=1 ∨ ∃ u, SingleBad p A s u
  · exact ⟨p,((f.normal h ht hm).raise hc).layout⟩
  have hh : SingleSpecial n b p A w s :=
    ⟨f,(f.unit (Nat.dvd_mul_right p A)).resolve_left (fun he=>hm (.inl he)),
      fun u he=>hm (.inr ⟨u,he⟩)⟩
  exact ⟨1,hh.layout (h.single_raise hc) ht⟩

theorem SingleRow.saved (f : SingleRow n b p A w s) (he : p*A=s*z)
    (hd : Removed p A d) (hh : z<d) : s∣d := by
  obtain ⟨q,hq,_,hd'⟩ := hd
  have ht : s≠q := by
    intro hm
    subst q
    rw [hd',Nat.mul_left_comm p s] at he
    have hv := Nat.eq_of_mul_eq_mul_left f.spos he
    have := Nat.le_mul_of_pos_left d (by have := f.hi;omega : 0<p)
    omega
  exact factor_of_other ⟨f.key,f.partA⟩ hd' hq ht

end A211384Rounding
#print axioms A211384Rounding.ManyRowData.single_raise
#print axioms A211384Rounding.SingleRow.layout
#print axioms A211384Rounding.SingleRow.saved
