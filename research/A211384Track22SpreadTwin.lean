import A211384Track22SpreadEdge

/-!
# Two deletions from one row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A F R S H s : Nat} {l : List Nat}

theorem SpreadRow.twin (f : SpreadRow n b p A w)
    (hr : IsPrime r) (hs : IsPrime s)
    (he : A=r*(s*F)) (hi : Live p A (p*(s*F))) (hj : Live p A (p*(r*F)))
    (hc : RowClose (s*F) (r*F)) :
    p%3=1 ∧ r%3=2 ∧ s%3=2 ∧ ∀ v, Factor A v → v≠r → v≠s → v%3=1 := by
  have hp : 0<p := by have := f.hi;omega
  have ht : RowClose (p*(s*F)) (p*(r*F)) :=
    ⟨fun e=>hc.ne (Nat.eq_of_mul_eq_mul_left hp e),
      by rw [Nat.mul_left_comm 6];exact Nat.mul_le_mul_left p hc.left,
      by rw [Nat.mul_left_comm 6];exact Nat.mul_le_mul_left p hc.right⟩
  have hd (v) (hv : Factor A v) (h₁ : v≠r) (h₂ : v≠s) : v∣p*F :=
    Nat.dvd_mul_left_of_dvd
      (factor_of_other (show Factor (s*F) v from ⟨hv.prime,factor_of_other hv he hr h₁⟩)
        rfl hs h₂) p
  have hg := f.near (r:=r) (s:=s) (R:=s) (S:=r) (F:=p*F) (H:=1)
    hi hj ht (by ac_rfl) (by ac_rfl) (by rw [he,Nat.one_mul];ac_rfl)
    (.inl rfl) (fun v hv _=>hd v hv)
  obtain ⟨h₁,h₂,_,hv⟩ := f.color hg hs.large hr.large (by decide)
  exact ⟨hv p ⟨f.prime,Nat.dvd_mul_right ..⟩,h₂,h₁,
    fun v hw h₃ h₄=>hv v ⟨hw.prime,hd v hw h₃ h₄⟩⟩

theorem SpreadRow.same_row (f : SpreadRow n b p A w)
    (hr : IsPrime r) (hs : IsPrime s) (hn : r≠s) (ha : r≠p) (hb : s≠p)
    (he : A=r*(s*F)) (hc : RowClose (s*F) (r*F)) :
    RowEdge p A (s*F) (r*F) ∧ RowEdge p A (p*(s*F)) (p*(r*F)) := by
  have he' : A=s*(r*F) := by rw [he,Nat.mul_left_comm]
  obtain ⟨hp,h₁,h₂,h₃⟩ := f.twin hr hs he
    (.inr (.inr ⟨_,⟨r,hr,ha,he⟩,rfl⟩)) (.inr (.inr ⟨_,⟨s,hs,hb,he'⟩,rfl⟩)) hc
  exact ⟨.inl ⟨hp,r,s,_,_,hr,hs,hn,he,he',h₁,h₂,.inl rfl,.inl rfl,h₃⟩,
    .inl ⟨hp,r,s,_,_,hr,hs,hn,he,he',h₁,h₂,.inr rfl,.inr rfl,h₃⟩⟩

end A211384Rounding
#print axioms A211384Rounding.SpreadRow.twin
#print axioms A211384Rounding.SpreadRow.same_row
